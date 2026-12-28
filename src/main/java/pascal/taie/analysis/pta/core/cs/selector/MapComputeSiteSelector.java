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
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.util.IdentityHashMap;
import java.util.Map;

/**
 * Call-site contexts for the JDK's {@code computeIfAbsent(Object, Function)}
 * methods (pta option {@code map-compute-site-contexts}), the contexts of the
 * wrapped selector for every other call.
 * <p>
 * A selector that analyses the JDK under one context merges the key and the
 * mapping function of every call of such a method, so the function's
 * {@code apply(key)} in the body passes every caller's key to every
 * caller's function (s119 an14: door B of the member pool). Under this
 * selector, each direct call of such a method is analysed under its own call
 * site, so the body's key and function are that call's arguments, and its
 * {@code apply(key)} gives each function only the keys of the calls that
 * pass it. A context only splits the analysis of a method: the result holds
 * every fact of a real execution as under any selector.
 * <p>
 * The rules:
 * <ul>
 * <li>a covered method is an instance method with a body, named
 * {@code computeIfAbsent} with parameters {@code (Object, Function)}, of a
 * class whose name starts with {@code java.};</li>
 * <li>a direct call of a covered method, at a call site that is no
 * {@code invokedynamic} and whose method reference has that same
 * subsignature, is analysed under the context of one element, the call
 * site; when the caller itself runs under such a context (a delegating
 * map such as {@code Collections$SynchronizedMap} or {@code Properties},
 * or a helper of the next rule such as {@code Provider#implComputeIfAbsent}),
 * the callee takes the caller's context;</li>
 * <li>a private method of a covered method's class, called from that
 * covered method under such a context with the covered method's function
 * parameter as an argument (TreeMap's
 * {@code callMappingFunctionWithCheck}), takes the caller's context;</li>
 * <li>an object allocated in a method under such a context gets the empty
 * heap context;</li>
 * <li>everything else is the wrapped selector's: reflective calls, method
 * handle and lambda calls of a covered method (their call site's method
 * reference is not {@code computeIfAbsent}) take the wrapped selector's
 * context, so the analysis of those calls is as without the option.</li>
 * </ul>
 * The cost is one analysis of a covered body (and its private
 * function-taking helpers) per direct call site that reaches it; the body's
 * other callees take the wrapped selector's contexts, whose answer for a
 * JDK method is the empty context under the client selector.
 * <p>
 * Contexts come from the wrapped selector's {@link TrieContext} factory,
 * whose empty context is shared, so the two selectors' contexts compare by
 * identity as one factory's.
 */
public final class MapComputeSiteSelector implements ContextSelector {

    private static final String METHOD_NAME = "computeIfAbsent";

    private static final Subsignature SUBSIGNATURE = Subsignature.get(
            "java.lang.Object computeIfAbsent(java.lang.Object,java.util.function.Function)");

    private static final String JDK_PREFIX = "java.";

    /**
     * Index of the function parameter of a covered method.
     */
    private static final int FUNCTION_PARAM = 1;

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    /**
     * Whether each method asked so far is covered.
     */
    private final Map<JMethod, Boolean> covered = new IdentityHashMap<>();

    /**
     * @param delegate the selector of every other call
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public MapComputeSiteSelector(ContextSelector delegate) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
    }

    /**
     * @return whether {@code method} is a covered {@code computeIfAbsent}
     */
    boolean isCovered(JMethod method) {
        Boolean answer = covered.get(method);
        if (answer == null) {
            answer = !method.isStatic() && !method.isAbstract() && !method.isNative()
                    && method.getName().equals(METHOD_NAME)
                    && method.getSubsignature().equals(SUBSIGNATURE)
                    && method.getDeclaringClass().getName().startsWith(JDK_PREFIX);
            covered.put(method, answer);
        }
        return answer;
    }

    /**
     * @return whether {@code context} is one direct call of a method with the
     * subsignature of the covered ones. Another selector may choose it too,
     * for a method of a map outside the JDK that the same call runs; the rules
     * are the same then, so they do not depend on which call comes first.
     */
    private static boolean isOwn(Context context) {
        return context.getLength() == 1 && context.getElementAt(0) instanceof Invoke invoke
                && isDirectCall(invoke);
    }

    private static boolean isDirectCall(Invoke invoke) {
        return !invoke.isDynamic() && invoke.getMethodRef().getSubsignature().equals(SUBSIGNATURE);
    }

    /**
     * The rule of this selector for a call.
     */
    private enum Rule {
        /** The wrapped selector's context. */
        DELEGATE,
        /** The call site's own context. */
        SITE,
        /** The caller's context, a call site of this selector. */
        CALLER
    }

    /**
     * @return the rule for {@code callee} at {@code callSite}; reads the
     * call and the caller's context, creates nothing
     */
    private Rule ruleOf(CSCallSite callSite, JMethod callee) {
        Invoke invoke = callSite.getCallSite();
        JMethod caller = invoke.getContainer();
        boolean ownCaller = isOwn(callSite.getContext());
        if (isCovered(callee)) {
            if (!isDirectCall(invoke)) {
                return Rule.DELEGATE;
            }
            return ownCaller ? Rule.CALLER : Rule.SITE;
        }
        if (ownCaller && isCovered(caller) && callee.isPrivate()
                && callee.getDeclaringClass() == caller.getDeclaringClass()) {
            Var function = caller.getIR().getParam(FUNCTION_PARAM);
            if (invoke.getInvokeExp().getArgs().contains(function)) {
                return Rule.CALLER;
            }
        }
        return Rule.DELEGATE;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return switch (ruleOf(callSite, callee)) {
            case SITE -> factory.make(callSite.getCallSite());
            case CALLER -> callSite.getContext();
            case DELEGATE -> delegate.selectContext(callSite, callee);
        };
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return switch (ruleOf(callSite, callee)) {
            case SITE -> factory.make(callSite.getCallSite());
            case CALLER -> callSite.getContext();
            case DELEGATE -> delegate.selectContext(callSite, recv, callee);
        };
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return isOwn(method.getContext())
                ? getEmptyContext()
                : delegate.selectHeapContext(method, obj);
    }

    /**
     * The delegate's answer. The analysis reads it only for the lambda call
     * edges ({@code LambdaAnalysis}), whose call site is the invocation of a
     * functional interface method: this selector gives such a call the
     * delegate's context, as its method reference is not a covered
     * method's subsignature unless a functional interface that extends
     * {@code Map} leaves {@code computeIfAbsent} as its one abstract method.
     * Even then a shared grouping would only analyse several invocations of
     * the method reference under the first one's context, which merges and
     * loses no fact.
     */
    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    /**
     * A context of this selector reads the call site and the caller's
     * context alone; every other call's is the delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return ruleOf(callSite, callee) != Rule.DELEGATE
                || delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * Never under a context of this selector (a call-site context does not
     * qualify), nor for a receiver allocated in a covered method or a private
     * method of its class, which may have the empty heap context under a
     * context of this selector; otherwise the delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        if (ruleOf(callSite, callee) != Rule.DELEGATE) {
            return false;
        }
        JMethod allocator = recv.getObject().getContainerMethod().orElse(null);
        return (allocator == null || !mayRunUnderOwnContext(allocator))
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    /**
     * None for a creation in a method that may run under a context of this
     * selector; any other body's is the delegate's.
     */
    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return mayRunUnderOwnContext(creation.site().getContainer())
                ? null
                : delegate.selectLambdaBodyContext(creation, callee);
    }

    /**
     * @return whether {@code method} is covered or a private method of a
     * class that declares a covered method
     */
    private boolean mayRunUnderOwnContext(JMethod method) {
        if (isCovered(method)) {
            return true;
        }
        if (!method.isPrivate()) {
            return false;
        }
        JMethod sibling = method.getDeclaringClass().getDeclaredMethod(SUBSIGNATURE);
        return sibling != null && isCovered(sibling);
    }
}
