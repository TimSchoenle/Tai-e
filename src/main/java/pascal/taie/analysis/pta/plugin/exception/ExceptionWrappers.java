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
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeSpecial;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.MethodNames;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.MultiMap;

import java.util.Map;
import java.util.Objects;
import java.util.Set;

/**
 * The wrapper objects of the {@link ExceptionWrappingEdge}s: one per call
 * site and its context, of the wrapper class the edge names, whose cause
 * field receives every exception that a callee of a wrapping edge from that
 * call site does not catch.
 */
final class ExceptionWrappers {

    private static final Descriptor WRAPPER_DESC = () -> "WrappedExceptionObj";

    /**
     * The constructor of a wrapper class that takes the cause.
     */
    private static final Subsignature CAUSE_INIT =
            Subsignature.get("void <init>(java.lang.Throwable)");

    /**
     * The wrapping edges of a call site: the name of their wrapper class
     * and the pointer of the cause field of its wrapper object, made when
     * a callee first does not catch an exception (the call site throws the
     * wrapper from then on); null before, so a call site whose callees
     * throw nothing adds no object and no pointer.
     */
    static final class Wrap {

        private final CSCallSite callSite;

        private final String wrapperName;

        private @Nullable InstanceField cause;

        private Wrap(CSCallSite callSite, String wrapperName) {
            this.callSite = callSite;
            this.wrapperName = wrapperName;
        }

        CSCallSite callSite() {
            return callSite;
        }
    }

    private final Solver solver;

    private final CSManager csManager;

    /**
     * Map from the name of a wrapper class to its cause field.
     */
    private final Map<String, JField> causeFields = Maps.newMap();

    private final Map<CSCallSite, Wrap> wraps = Maps.newMap();

    /**
     * Map from each callee of a wrapping edge to the wraps of the call sites
     * of those edges.
     */
    private final MultiMap<CSMethod, Wrap> wrapsOfCallee = Maps.newMultiMap();

    ExceptionWrappers(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
    }

    /**
     * Records a wrapping edge from {@code callSite} to {@code callee}.
     *
     * @param wrapperName the name of the wrapper class of the edge
     * @return the wrap of {@code callSite} if this is its first edge to
     * {@code callee}, else null
     */
    @Nullable Wrap add(CSCallSite callSite, CSMethod callee, String wrapperName) {
        Wrap wrap = wraps.computeIfAbsent(callSite, site -> new Wrap(site, wrapperName));
        return wrapsOfCallee.put(callee, wrap) ? wrap : null;
    }

    /**
     * @return whether no wrapping edge is recorded
     */
    boolean isEmpty() {
        return wraps.isEmpty();
    }

    /**
     * @return the wraps of the call sites of the wrapping edges to
     * {@code callee}
     */
    Set<Wrap> of(CSMethod callee) {
        return wrapsOfCallee.get(callee);
    }

    /**
     * Adds {@code exceptions}, which a callee of a wrapping edge from the
     * call site of {@code wrap} does not catch, to the cause field of its
     * wrapper.
     *
     * @return the wrapper if the call site did not throw it yet (the caller
     * makes the call site throw it), else null
     */
    @Nullable CSObj wrap(Wrap wrap, Set<CSObj> exceptions) {
        // copy element by element: the exception sets are numbered locally
        PointsToSet causes = solver.makePointsToSet();
        for (CSObj exception : exceptions) {
            causes.addObject(exception);
        }
        InstanceField cause = wrap.cause;
        CSObj made = null;
        if (cause == null) {
            made = makeWrapper(wrap);
            cause = wrap.cause;
        }
        solver.addPointsTo(Objects.requireNonNull(cause), causes);
        return made;
    }

    /**
     * Makes the wrapper object of {@code wrap} and the pointer of its cause
     * field.
     *
     * @return the wrapper object
     */
    private CSObj makeWrapper(Wrap wrap) {
        String wrapperName = wrap.wrapperName;
        CSCallSite callSite = wrap.callSite;
        JClass wrapperClass = solver.getHierarchy().getClass(wrapperName);
        if (wrapperClass == null) {
            throw new IllegalStateException("exception wrapper class "
                    + wrapperName + " of " + callSite + " is not in the world");
        }
        JField causeField = causeFields.computeIfAbsent(wrapperName, name -> causeField(wrapperClass));
        Invoke invoke = callSite.getCallSite();
        Obj obj = solver.getHeapModel().getMockObj(WRAPPER_DESC, invoke,
                wrapperClass.getType(), invoke.getContainer());
        CSObj wrapper = csManager.getCSObj(callSite.getContext(), obj);
        wrap.cause = csManager.getInstanceField(wrapper, causeField);
        return wrapper;
    }

    /**
     * @return the instance field that the constructor
     * {@code <init>(java.lang.Throwable)} of {@code wrapperClass} stores its
     * parameter in, read from its body
     * @throws IllegalStateException if the class has no such constructor, or
     *                               as {@link #storedIn}
     */
    static JField causeField(JClass wrapperClass) {
        JMethod init = wrapperClass.getDeclaredMethod(CAUSE_INIT);
        if (init == null || init.isAbstract() || init.isNative()) {
            throw new IllegalStateException(wrapperClass
                    + " has no constructor " + CAUSE_INIT + " with a body");
        }
        return storedIn(init, 0);
    }

    /**
     * @return the instance field that the constructor {@code init} stores its
     * parameter {@code index} in, itself or by the constructor of its class or
     * superclass that it calls, read from the bodies
     * @throws IllegalStateException if it stores the parameter in no field or
     *                               in more than one
     */
    static JField storedIn(JMethod init, int index) {
        IR ir = init.getIR();
        Var self = ir.getThis();
        Var param = ir.getParam(index);
        JField found = null;
        for (Stmt stmt : ir) {
            JField field = null;
            if (stmt instanceof StoreField store
                    && store.getFieldAccess() instanceof InstanceFieldAccess access
                    && access.getBase().equals(self)
                    && store.getRValue().equals(param)) {
                field = store.getFieldRef().resolve();
            } else if (stmt instanceof Invoke call
                    && call.getInvokeExp() instanceof InvokeSpecial special
                    && special.getBase().equals(self)
                    && special.getMethodRef().getName().equals(MethodNames.INIT)
                    && special.getArgs().contains(param)) {
                field = storedIn(special.getMethodRef().resolve(), special.getArgs().indexOf(param));
            }
            if (field != null) {
                if (found != null && !found.equals(field)) {
                    throw new IllegalStateException(init + " stores its parameter in "
                            + found + " and " + field);
                }
                found = field;
            }
        }
        if (found == null) {
            throw new IllegalStateException(init + " stores its parameter in no field");
        }
        return found;
    }
}
