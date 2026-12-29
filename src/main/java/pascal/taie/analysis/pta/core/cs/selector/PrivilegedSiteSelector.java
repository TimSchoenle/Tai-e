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
package pascal.taie.analysis.pta.core.cs.selector;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.ContextFactory;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;

import java.util.List;

/**
 * Call-site contexts for the static methods of
 * {@code java.security.AccessController} (pta option
 * {@code privileged-bodies}), the contexts of the wrapped selector for every
 * other call.
 * <p>
 * With the option the bodies of {@code doPrivileged} are analysed as the code
 * they are, instead of a call of {@code run()} at the call site: only the
 * bodies wrap a checked exception of a {@code PrivilegedExceptionAction} in a
 * {@code PrivilegedActionException}. Under one context the actions and results
 * of all callers would meet there. A context only splits the analysis of a
 * method: no premise.
 * <p>
 * The rules:
 * <ul>
 * <li>a direct call of a static method of {@code AccessController} from
 * another class is analysed under the caller's context with the call site
 * added at its end;</li>
 * <li>a static method of {@code AccessController} called from such a one takes
 * its context, and so does an object made in either;</li>
 * <li>for everything else the wrapped selector is asked, with the caller's
 * context without the added element.</li>
 * </ul>
 * So this selector has to be asked first. Only a method outside of
 * {@code AccessController} adds the element, and the context of such a method
 * never ends with it (checked): a context is at most one element longer than
 * those of the wrapped selector, however actions nest. An object made in
 * {@code AccessController} has the element in its heap context, where a
 * selector that takes contexts from receivers finds it and cuts it to its own
 * limit.
 */
public final class PrivilegedSiteSelector implements ContextSelector {

    public static final String OPTION = "privileged-bodies";

    private static final String CONTROLLER = "java.security.AccessController";

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    /**
     * @param delegate the selector of every other call
     * @throws ConfigException          if a method that runs an action has no
     *                                  body to analyse (Java 8: native)
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public PrivilegedSiteSelector(ContextSelector delegate, ClassHierarchy hierarchy) {
        requireBodies(hierarchy.getJREClass(CONTROLLER));
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
    }

    private static void requireBodies(@Nullable JClass controller) {
        List<JMethod> actions = controller == null ? List.of()
                : controller.getDeclaredMethods().stream()
                .filter(method -> method.getName().contains("rivileged")).toList();
        if (actions.isEmpty()) {
            throw new ConfigException(OPTION + ": the world has no " + CONTROLLER + "#doPrivileged");
        }
        for (JMethod action : actions) {
            if (action.isNative() || action.isAbstract()) {
                throw new ConfigException(OPTION + ": " + action + " has no body to analyse");
            }
        }
    }

    /**
     * @return {@code selector}, or the one it wraps if it is of this class
     */
    public static ContextSelector inside(ContextSelector selector) {
        return selector instanceof PrivilegedSiteSelector own ? own.delegate : selector;
    }

    private static boolean isOfController(JMethod method) {
        return method.isStatic() && method.getDeclaringClass().getName().equals(CONTROLLER);
    }

    private static boolean isDirectCall(Invoke invoke) {
        return !invoke.isDynamic()
                && invoke.getMethodRef().getDeclaringClass().getName().equals(CONTROLLER);
    }

    /**
     * @return whether the last element of {@code context} is one that this
     * selector added. No other selector adds one like it, a call site that
     * leads into {@code AccessController}: those calls are selected here.
     */
    private static boolean isOwn(Context context) {
        int length = context.getLength();
        return length > 0 && context.getElementAt(length - 1) instanceof Invoke invoke
                && isDirectCall(invoke) && !isOfController(invoke.getContainer());
    }

    /**
     * @return {@code callSite} as the wrapped selector may see it
     * @throws AnalysisException if a method outside of
     *                           {@code AccessController} runs under a
     *                           context of this selector
     */
    private CSCallSite outside(CSCallSite callSite) {
        Context context = callSite.getContext();
        if (!isOwn(context)) {
            return callSite;
        }
        if (!isOfController(callSite.getCallSite().getContainer())) {
            throw new AnalysisException(OPTION + ": a context left " + CONTROLLER
                    + ": " + callSite);
        }
        Object[] elements = new Object[context.getLength() - 1];
        for (int i = 0; i < elements.length; ++i) {
            elements[i] = context.getElementAt(i);
        }
        return callSite.under(elements.length == 0 ? getEmptyContext() : factory.make(elements));
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        if (isOfController(callee)) {
            Invoke invoke = callSite.getCallSite();
            Context context = callSite.getContext();
            if (isOwn(context)) {
                return context;
            }
            if (isDirectCall(invoke) && !isOfController(invoke.getContainer())) {
                return factory.append(context, invoke, context.getLength() + 1);
            }
        }
        return delegate.selectContext(outside(callSite), callee);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return delegate.selectContext(outside(callSite), recv, callee);
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return isOwn(method.getContext()) ? method.getContext()
                : delegate.selectHeapContext(method, obj);
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return delegate.isInstanceContextReceiverFree(outside(callSite), callee);
    }

    /**
     * Never for a receiver under a context of this selector; otherwise the
     * delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return !isOwn(recv.getContext())
                && delegate.isInstanceContextReceiverExact(outside(callSite), recv, callee);
    }

    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return delegate.selectLambdaBodyContext(creation, callee);
    }
}
