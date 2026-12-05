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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.FieldRef;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.FieldStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Reflections;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.TypeSystem;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * The targets of the one {@code Method.invoke} of
 * {@code ManagementFactoryHelper$LoggingMXBeanAccess#invoke} (option
 * {@code reflection-logging-access}, owner premise P37): its Method objects
 * come from field {@code methods}, which holds only what the JDK's own
 * initializer {@code initMethodMap} puts there, the methods
 * {@code getMethods()} gives for the interface that initializer loads by the
 * name of a string constant. Nobody else writes the field, the map or the
 * Method objects in it, and {@code HashMap.get} and the unmodifiable wrapper
 * return what was stored (unmodified JDK). The analysis merges the values of
 * every {@code HashMap} of the JDK, so the call there meets far more Method
 * objects than that.
 * <p>
 * The rule takes effect only when the bytecode has exactly the shape the
 * premise speaks of ({@link #read}); else it is off and says why in one log
 * line. {@link HeldTargets} holds back the other targets of that call, never
 * a receiver; a context of the call whose receivers have no object of the
 * interface when the work list is empty ({@link #holdsIn}) gets the held
 * targets back, and keeps every target from then on: an implementation the
 * analysis does not know of must not lose an edge.
 */
final class LoggingAccessTargets implements HeldTargets.Rule {

    private static final Logger logger = LogManager.getLogger(LoggingAccessTargets.class);

    /**
     * The JDK class the rule is about.
     */
    static final String ACCESS = "sun.management.ManagementFactoryHelper$LoggingMXBeanAccess";

    private static final String MAP = "java.util.Map";

    private static final String COLLECTIONS = "java.util.Collections";

    /**
     * The call that the rule is about.
     */
    private final Invoke site;

    /**
     * The interface whose methods the map holds.
     */
    private final JClass intf;

    /**
     * The methods {@code Class.getMethods()} can return for {@link #intf}.
     */
    private final Set<JMethod> targets;

    private LoggingAccessTargets(Invoke site, JClass intf, Set<JMethod> targets) {
        this.site = site;
        this.intf = intf;
        this.targets = targets;
    }

    /**
     * @return the rule for {@link #ACCESS}, or {@code null} when its shape
     * does not match (logged)
     */
    static @Nullable LoggingAccessTargets of(ClassHierarchy hierarchy) {
        Shape shape = read(hierarchy, ACCESS);
        if (shape.mismatch() != null) {
            logger.info("Reflection logging access: off, {}", shape.mismatch());
            return null;
        }
        LoggingAccessTargets rule = new LoggingAccessTargets(
                shape.site(), shape.intf(), shape.targets());
        logger.info("Reflection logging access: on, {} takes the {} methods of {}",
                rule.site, rule.targets.size(), rule.intf.getName());
        return rule;
    }

    /**
     * The shape of class {@code accessName}: the call, the interface and
     * its methods, or the reason why the shape does not match.
     */
    record Shape(@Nullable Invoke site, @Nullable JClass intf, Set<JMethod> targets,
                 @Nullable String mismatch) {

        private static Shape mismatch(String reason) {
            return new Shape(null, null, Set.of(), reason);
        }
    }

    /**
     * Reads the shape of class {@code accessName}. It matches when
     * <ul>
     *     <li>its field {@code methods} of type {@code Map} is written once,
     *     in a constructor, with what {@code initMethodMap(Object)} of the
     *     class returns, and read once, in {@code invoke(String, Object[])},
     *     by the code of the classes of its package (the field is package
     *     private);</li>
     *     <li>{@code invoke} calls {@code Map.get} once on what it read, and
     *     {@code Method.invoke} once, on what that returns;</li>
     *     <li>{@code initMethodMap} calls {@code loadLoggingClass(String)} of
     *     the class once, with a string constant that names a class of the
     *     world that is not phantom, and {@code getMethods()} once on what
     *     that returns; it calls {@code putIfAbsent} once, on the map that it
     *     passes to its one {@code Collections.unmodifiableMap}, and returns
     *     only what that or {@code Collections.emptyMap} returns.</li>
     * </ul>
     */
    static Shape read(ClassHierarchy hierarchy, String accessName) {
        JClass access = hierarchy.getClass(accessName);
        if (access == null || access.isPhantom()) {
            return Shape.mismatch("no class " + accessName);
        }
        JField field = access.getDeclaredField("methods");
        if (field == null || !field.getType().getName().equals(MAP)) {
            return Shape.mismatch("no field methods of type " + MAP);
        }
        JMethod invoke = access.getDeclaredMethod(
                Subsignature.get("java.lang.Object invoke(java.lang.String,java.lang.Object[])"));
        JMethod init = access.getDeclaredMethod(
                Subsignature.get(MAP + " initMethodMap(java.lang.Object)"));
        JMethod load = access.getDeclaredMethod(
                Subsignature.get("java.lang.Class loadLoggingClass(java.lang.String)"));
        if (invoke == null || init == null || load == null || hasNoBody(invoke) || hasNoBody(init)) {
            return Shape.mismatch("no method invoke, initMethodMap or loadLoggingClass");
        }
        List<StoreField> stores = new ArrayList<>();
        List<LoadField> loads = new ArrayList<>();
        String pkg = packageOf(accessName);
        hierarchy.allClasses()
                .filter(c -> !c.isPhantom() && packageOf(c.getName()).equals(pkg))
                .flatMap(c -> c.getDeclaredMethods().stream())
                .filter(m -> !hasNoBody(m))
                .flatMap(m -> m.getIR().stmts())
                .forEach(stmt -> {
                    if (stmt instanceof FieldStmt<?, ?> fieldStmt && isField(fieldStmt.getFieldRef(), field)) {
                        if (stmt instanceof StoreField store) {
                            stores.add(store);
                        } else if (stmt instanceof LoadField load1) {
                            loads.add(load1);
                        }
                    }
                });
        if (stores.size() != 1 || loads.size() != 1) {
            return Shape.mismatch(stores.size() + " writers and " + loads.size()
                    + " readers of field methods");
        }
        StoreField store = stores.get(0);
        IR storeIR = store.getRValue().getMethod().getIR();
        Invoke initCall = onlyDefiningCall(storeIR, store.getRValue());
        if (!storeIR.getMethod().isConstructor()
                || storeIR.getMethod().getDeclaringClass() != access
                || initCall == null || !isCallOf(initCall, accessName, "initMethodMap")) {
            return Shape.mismatch("field methods is not written by a constructor"
                    + " with what initMethodMap returns");
        }
        LoadField fieldLoad = loads.get(0);
        if (fieldLoad.getLValue().getMethod() != invoke) {
            return Shape.mismatch("field methods is read outside of invoke");
        }
        Invoke site = methodInvokeOf(invoke, fieldLoad.getLValue());
        if (site == null) {
            return Shape.mismatch("invoke does not call Method.invoke once"
                    + " on what Map.get of field methods returns");
        }
        JClass intf = loadedInterface(hierarchy, init, accessName);
        if (intf == null) {
            return Shape.mismatch("initMethodMap does not take the methods of one class"
                    + " loaded by a constant name into one unmodifiable map");
        }
        // Class.getMethods() of an interface leaves out the implicit methods of
        // Object, which Reflections.getMethods walks to as the superclass. The
        // static methods of superinterfaces stay in: a larger set is sound.
        Set<JMethod> targets = Reflections.getMethods(intf)
                .filter(m -> !intf.isInterface() || m.getDeclaringClass().isInterface())
                .collect(Collectors.toUnmodifiableSet());
        return new Shape(site, intf, targets, null);
    }

    private static boolean hasNoBody(JMethod method) {
        return method.isAbstract() || method.isNative();
    }

    private static String packageOf(String className) {
        int dot = className.lastIndexOf('.');
        return dot < 0 ? "" : className.substring(0, dot);
    }

    private static boolean isField(FieldRef ref, JField field) {
        return ref.getDeclaringClass() == field.getDeclaringClass()
                && ref.getName().equals(field.getName());
    }

    private static boolean isCallOf(Invoke call, String className, String methodName) {
        MethodRef ref = call.getMethodRef();
        return ref.getDeclaringClass().getName().equals(className)
                && ref.getName().equals(methodName);
    }

    /**
     * @return the call that defines {@code var}, when it is its only
     * definition, else {@code null}
     */
    private static @Nullable Invoke onlyDefiningCall(IR ir, Var var) {
        List<DefinitionStmt<?, ?>> defs = definitions(ir, var);
        return defs.size() == 1 && defs.get(0) instanceof Invoke call ? call : null;
    }

    private static List<DefinitionStmt<?, ?>> definitions(IR ir, Var var) {
        return ir.stmts()
                .filter(stmt -> stmt instanceof DefinitionStmt<?, ?> def && def.getLValue() == var)
                .<DefinitionStmt<?, ?>>map(stmt -> (DefinitionStmt<?, ?>) stmt)
                .toList();
    }

    /**
     * @return the only call that has {@code base} as its receiver, else
     * {@code null}
     */
    private static @Nullable Invoke onlyCallOn(Var base) {
        List<Invoke> calls = base.getInvokes();
        return calls.size() == 1 ? calls.get(0) : null;
    }

    /**
     * @return the only {@code Method.invoke} of {@code invoke}, when its
     * receiver is defined only by what the only call on {@code map},
     * {@code Map.get}, returns, directly or through one cast
     */
    private static @Nullable Invoke methodInvokeOf(JMethod invoke, Var map) {
        IR ir = invoke.getIR();
        List<Invoke> sites = calls(ir, ClassNames.METHOD, "invoke");
        Invoke get = onlyCallOn(map);
        if (sites.size() != 1 || get == null || !isCallOf(get, MAP, "get")
                || !(sites.get(0).getInvokeExp() instanceof InvokeInstanceExp exp)) {
            return null;
        }
        List<DefinitionStmt<?, ?>> defs = definitions(ir, exp.getBase());
        if (defs.size() == 1 && defs.get(0) instanceof Cast cast) {
            defs = definitions(ir, cast.getRValue().getValue());
        }
        return defs.size() == 1 && defs.get(0) == get ? sites.get(0) : null;
    }

    private static @Nullable JClass loadedInterface(
            ClassHierarchy hierarchy, JMethod init, String accessName) {
        IR ir = init.getIR();
        List<Invoke> loadCalls = calls(ir, accessName, "loadLoggingClass");
        List<Invoke> puts = ir.invokes(false)
                .filter(call -> call.getMethodRef().getName().equals("putIfAbsent"))
                .toList();
        List<Invoke> wraps = calls(ir, COLLECTIONS, "unmodifiableMap");
        if (loadCalls.size() != 1 || puts.size() != 1 || wraps.size() != 1) {
            return null;
        }
        Var name = loadCalls.get(0).getInvokeExp().getArg(0);
        Var loaded = loadCalls.get(0).getResult();
        Invoke getMethods = loaded == null ? null : onlyCallOn(loaded);
        if (!name.isConst() || !(name.getConstValue() instanceof StringLiteral literal)
                || getMethods == null || !isCallOf(getMethods, ClassNames.CLASS, "getMethods")
                || !(puts.get(0).getInvokeExp() instanceof InvokeInstanceExp put)
                || put.getBase() != wraps.get(0).getInvokeExp().getArg(0)) {
            return null;
        }
        for (Var ret : ir.getReturnVars()) {
            for (DefinitionStmt<?, ?> def : definitions(ir, ret)) {
                if (!(def instanceof Invoke call) || !(isCallOf(call, COLLECTIONS, "unmodifiableMap")
                        || isCallOf(call, COLLECTIONS, "emptyMap"))) {
                    return null;
                }
            }
        }
        JClass intf = hierarchy.getClass(literal.getString());
        return intf == null || intf.isPhantom() ? null : intf;
    }

    private static List<Invoke> calls(IR ir, String className, String methodName) {
        return ir.invokes(false).filter(call -> isCallOf(call, className, methodName)).toList();
    }

    @Override
    public Invoke site() {
        return site;
    }

    @Override
    public boolean admits(JMethod target) {
        return targets.contains(target);
    }

    /**
     * @return whether a receiver of the call in {@code context} is an object
     * of the interface: the implementation object the premise speaks of
     */
    @Override
    public boolean holdsIn(Context context, Solver solver) {
        TypeSystem typeSystem = solver.getTypeSystem();
        for (CSVar receivers : solver.getCSManager().getCSVarsOf(site.getInvokeExp().getArg(0))) {
            if (receivers.getContext().equals(context)) {
                for (CSObj receiver : solver.getPointsToSetOf(receivers)) {
                    if (typeSystem.isSubtype(intf.getType(), receiver.getObject().getType())) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    @Override
    public String name() {
        return "LoggingMXBeanAccess";
    }
}
