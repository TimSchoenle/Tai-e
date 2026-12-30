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

package pascal.taie.analysis.pta.plugin.exception;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.plugin.util.InvokeHandler;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;

import static pascal.taie.analysis.pta.plugin.util.InvokeUtils.BASE;

/**
 * The calls that start a class they are handed as an object: by its name, its
 * class object or one of its members (option {@code class-start-exceptions},
 * see {@link ClassStartExceptions}). The error comes out of the call itself,
 * not inside an {@code InvocationTargetException}, and the call starts the
 * class also where it then finds no target, for instance with a wrong number
 * of arguments.
 * <p>
 * Most of them end in {@code Unsafe.ensureClassInitialized}, which is no place
 * of its own: it is one body, and would hand every class to every caller.
 * Not here, so what these start stays lost: calls and accesses through a
 * method handle, and classes that a text or an object names which the
 * analysis does not know.
 */
public final class ClassStartPlaces extends AnalysisModelPlugin {

    /**
     * Calls {@code values()} of the enum in its receiver by a method object,
     * and is the one body for all of them; the lookups that end here have the
     * enum themselves.
     */
    private static final String SHARED_ENUM_LOOKUP =
            "<java.lang.Class: java.lang.Object[] getEnumConstantsShared()>";

    private static final String NEW_PROXY =
            "<java.lang.reflect.Proxy: java.lang.Object newProxyInstance"
                    + "(java.lang.ClassLoader,java.lang.Class[],java.lang.reflect.InvocationHandler)>";

    private final ExceptionAnalysis exceptions;

    private final @Nullable JMethod newProxy;

    /**
     * Map from the result of a call that makes a proxy to the calls.
     */
    private final MultiMap<Var, Invoke> proxies = Maps.newMultiMap();

    public ClassStartPlaces(Solver solver, ExceptionAnalysis exceptions) {
        super(solver);
        this.exceptions = exceptions;
        this.newProxy = hierarchy.getMethod(NEW_PROXY);
    }

    private void mayStart(Context context, Invoke invoke, @Nullable JClass cls) {
        if (cls != null
                && !invoke.getContainer().getSignature().equals(SHARED_ENUM_LOOKUP)) {
            exceptions.mayStart(csManager.getCSMethod(context, invoke.getContainer()), invoke, cls);
        }
    }

    @InvokeHandler(signature = "<java.lang.Class: java.lang.Class forName(java.lang.String)>",
            argIndexes = {0})
    public void named(Context context, Invoke invoke, PointsToSet names) {
        for (CSObj name : names) {
            String text = CSObjs.toString(name);
            mayStart(context, invoke, text == null ? null : hierarchy.getClass(text));
        }
    }

    @InvokeHandler(signature =
            "<java.lang.Class: java.lang.Class forName(java.lang.String,boolean,java.lang.ClassLoader)>",
            argIndexes = {0})
    public void namedWithLoader(Context context, Invoke invoke, PointsToSet names) {
        Var starts = invoke.getInvokeExp().getArg(1);
        if (!(starts.isConst() && starts.getConstValue() instanceof IntLiteral value
                && value.getValue() == 0)) {
            named(context, invoke, names);
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Enum: java.lang.Enum valueOf(java.lang.Class,java.lang.String)>",
            "<java.util.EnumSet: java.util.EnumSet noneOf(java.lang.Class)>",
            "<java.util.EnumSet: java.util.EnumSet allOf(java.lang.Class)>",
            "<java.util.EnumMap: void <init>(java.lang.Class)>",
            "<java.io.ObjectStreamClass: java.io.ObjectStreamClass lookup(java.lang.Class)>",
            "<java.io.ObjectStreamClass: java.io.ObjectStreamClass lookupAny(java.lang.Class)>",
            "<java.lang.invoke.MethodHandles$Lookup: java.lang.Class ensureInitialized(java.lang.Class)>",
            "<sun.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>",
            "<jdk.internal.misc.Unsafe: java.lang.Object allocateInstance(java.lang.Class)>"},
            argIndexes = {0})
    public void handed(Context context, Invoke invoke, PointsToSet classes) {
        for (CSObj each : classes) {
            mayStart(context, invoke, CSObjs.toClass(each));
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.Class: java.lang.Object[] getEnumConstants()>",
            "<java.lang.Class: java.lang.Object newInstance()>"},
            argIndexes = {BASE})
    public void asked(Context context, Invoke invoke, PointsToSet classes) {
        handed(context, invoke, classes);
    }

    @InvokeHandler(signature =
            "<java.lang.reflect.Method: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>",
            argIndexes = {BASE})
    public void invoked(Context context, Invoke invoke, PointsToSet methods) {
        for (CSObj each : methods) {
            JMethod method = CSObjs.toMethod(each);
            mayStart(context, invoke, method == null ? null : method.getDeclaringClass());
        }
    }

    /**
     * An abstract class does not start: {@code InstantiationException} comes
     * first.
     */
    @InvokeHandler(signature =
            "<java.lang.reflect.Constructor: java.lang.Object newInstance(java.lang.Object[])>",
            argIndexes = {BASE})
    public void constructed(Context context, Invoke invoke, PointsToSet constructors) {
        for (CSObj each : constructors) {
            JMethod constructor = CSObjs.toConstructor(each);
            mayStart(context, invoke, constructor == null || constructor.getDeclaringClass().isAbstract()
                    ? null : constructor.getDeclaringClass());
        }
    }

    @InvokeHandler(signature = {
            "<java.lang.reflect.Field: java.lang.Object get(java.lang.Object)>",
            "<java.lang.reflect.Field: boolean getBoolean(java.lang.Object)>",
            "<java.lang.reflect.Field: byte getByte(java.lang.Object)>",
            "<java.lang.reflect.Field: char getChar(java.lang.Object)>",
            "<java.lang.reflect.Field: short getShort(java.lang.Object)>",
            "<java.lang.reflect.Field: int getInt(java.lang.Object)>",
            "<java.lang.reflect.Field: long getLong(java.lang.Object)>",
            "<java.lang.reflect.Field: float getFloat(java.lang.Object)>",
            "<java.lang.reflect.Field: double getDouble(java.lang.Object)>",
            "<java.lang.reflect.Field: void set(java.lang.Object,java.lang.Object)>",
            "<java.lang.reflect.Field: void setBoolean(java.lang.Object,boolean)>",
            "<java.lang.reflect.Field: void setByte(java.lang.Object,byte)>",
            "<java.lang.reflect.Field: void setChar(java.lang.Object,char)>",
            "<java.lang.reflect.Field: void setShort(java.lang.Object,short)>",
            "<java.lang.reflect.Field: void setInt(java.lang.Object,int)>",
            "<java.lang.reflect.Field: void setLong(java.lang.Object,long)>",
            "<java.lang.reflect.Field: void setFloat(java.lang.Object,float)>",
            "<java.lang.reflect.Field: void setDouble(java.lang.Object,double)>"},
            argIndexes = {BASE})
    public void accessed(Context context, Invoke invoke, PointsToSet fields) {
        for (CSObj each : fields) {
            JField field = CSObjs.toField(each);
            mayStart(context, invoke, field == null || !field.isStatic() ? null : field.getDeclaringClass());
        }
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        super.onNewStmt(stmt, container);
        if (newProxy != null && stmt instanceof Invoke invoke && invoke.getResult() != null
                && !invoke.isDynamic() && newProxy.equals(invoke.getMethodRef().resolveNullable())) {
            proxies.put(invoke.getResult(), invoke);
        }
    }

    /**
     * A proxy class starts the interfaces that a class starts; it is told by
     * the type of the object the call gives.
     */
    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        super.onNewPointsToSet(csVar, pts);
        for (Invoke invoke : proxies.get(csVar.getVar())) {
            for (CSObj proxy : pts) {
                if (proxy.getObject().getType() instanceof ClassType type) {
                    mayStart(csVar.getContext(), invoke, type.getJClass());
                }
            }
        }
    }
}
