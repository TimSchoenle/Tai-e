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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ArrayType;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Set;

/**
 * Call-site contexts for {@code sun.reflect.misc.MethodUtil#invoke} and the
 * trampoline it bounces through (pta option
 * {@code method-util-site-contexts}), the contexts of the wrapped selector
 * for every other call.
 * <p>
 * {@code MethodUtil.invoke(m, obj, params)} passes its three arguments to
 * {@code Trampoline.invoke}, which calls {@code m.invoke(obj, params)}.
 * Under one context, the methods of every caller meet the arguments of
 * every caller: a {@code Method} that one caller passes with a String, a
 * component or no argument at all gets the Class objects that another one
 * passes. Under this selector each direct call of {@code MethodUtil.invoke}
 * is analysed under its own call site, and the trampoline under the context
 * of the {@code MethodUtil.invoke} that entered it, so a method gets only
 * the arguments of the calls that pass it. A context only splits the
 * analysis of a method: the result holds every fact of a real execution, as
 * under any selector. No premise.
 * <p>
 * The rules:
 * <ul>
 * <li>a direct call of {@code MethodUtil.invoke(Method, Object, Object[])}
 * (its method reference names that method, no {@code invokedynamic}) is
 * analysed under the context of one element, the call site;</li>
 * <li>{@code Trampoline.invoke(Method, Object, Object[])}, called from
 * {@code MethodUtil.invoke} under such a context, takes that context;</li>
 * <li>an array allocated under such a context, the argument array of the
 * bounce, has that context as its heap context, every other object the
 * empty one;</li>
 * <li>everything else is the wrapped selector's, with the empty context in
 * place of such a context where the wrapped selector hands on the caller's
 * (a static method under object sensitivity): the targets of the trampoline
 * get no context of this selector
 * ({@link ServiceLoaderSiteSelector} puts its call site into the name of
 * the place of a ServiceLoader made there). Where the wrapped selector keeps more
 * than one element, theirs can hold the call site of MethodUtil.invoke.</li>
 * </ul>
 * The cost is one analysis of the two bodies per call site of the JDK that
 * reaches them (package {@code sun.reflect.misc} is not exported).
 */
public final class MethodUtilSiteSelector implements ContextSelector {

    private static final String UTIL = "sun.reflect.misc.MethodUtil";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    private static final Subsignature INVOKE = Subsignature.get("java.lang.Object invoke("
            + "java.lang.reflect.Method,java.lang.Object,java.lang.Object[])");

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    /**
     * The contexts this selector made: one call site each.
     */
    private final Set<Context> ownContexts = Collections.newSetFromMap(new IdentityHashMap<>());

    /**
     * @param delegate the selector of every other call
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public MethodUtilSiteSelector(ContextSelector delegate) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
    }

    /**
     * @return whether {@code context} is the context of one direct call of
     * {@code MethodUtil.invoke}: its one element is that call site, and the
     * calls made under it are made for that call
     */
    public boolean isCallerContext(Context context) {
        return ownContexts.contains(context);
    }

    /**
     * @return the context of static method {@code callee} at
     * {@code callSite} by the first two rules, or {@code null} when it is
     * the wrapped selector's
     */
    private @Nullable Context ownContext(CSCallSite callSite, JMethod callee) {
        Invoke invoke = callSite.getCallSite();
        if (isInvokeOf(UTIL, callee)) {
            if (invoke.isDynamic()
                    || !invoke.getMethodRef().getDeclaringClass().getName().equals(UTIL)
                    || !invoke.getMethodRef().getSubsignature().equals(INVOKE)) {
                return null;
            }
            Context context = factory.make(invoke);
            ownContexts.add(context);
            return context;
        }
        return isInvokeOf(TRAMPOLINE, callee) && isInvokeOf(UTIL, invoke.getContainer())
                && ownContexts.contains(callSite.getContext()) ? callSite.getContext() : null;
    }

    private static boolean isInvokeOf(String className, JMethod method) {
        return method.isStatic() && method.getDeclaringClass().getName().equals(className)
                && method.getSubsignature().equals(INVOKE);
    }

    private Context withoutOwn(Context context) {
        return ownContexts.contains(context) ? getEmptyContext() : context;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Context own = ownContext(callSite, callee);
        return own != null ? own : withoutOwn(delegate.selectContext(callSite, callee));
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return withoutOwn(delegate.selectContext(callSite, recv, callee));
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        if (!ownContexts.contains(method.getContext())) {
            return delegate.selectHeapContext(method, obj);
        }
        return obj.getType() instanceof ArrayType ? method.getContext() : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * Never for a receiver under a context of this selector, the argument
     * array of the bounce; otherwise the delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return !ownContexts.contains(recv.getContext())
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return delegate.selectLambdaBodyContext(creation, callee);
    }
}
