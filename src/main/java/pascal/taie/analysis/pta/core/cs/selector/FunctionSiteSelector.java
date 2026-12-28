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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;

/**
 * Call-site contexts for the application methods that are handed a function
 * (pta option {@code function-site-contexts}).
 * <p>
 * A helper that runs the function it is handed runs, when it is analysed
 * once, the functions of all its callers for each of them. Here, where the
 * wrapped selector gives the empty context
 * ({@link ApplicationMethods} says what the application is):
 * <ul>
 * <li>an application method with a parameter of a functional interface is
 * analysed under its call site, a context of one element;</li>
 * <li>so is a method of a library that only runs the function or hands it on
 * ({@link FunctionForwarders}), when the application calls it;</li>
 * <li>called from a method that runs under such a context, both take the
 * caller's, through any number of calls: a context stays one call site;</li>
 * <li>with the value {@code closures}, so is an application method with
 * parameters that makes an object of an anonymous class; that object gets the
 * call site as its heap context, the methods of the anonymous class run
 * under it, and so do the lambda bodies such methods call. A helper that
 * returns an anonymous object holding its arguments then gives each caller
 * an object of its own.</li>
 * </ul>
 * Methods that no object leaves keep the wrapped selector's context.
 */
public final class FunctionSiteSelector extends SplittingSelector {

    /**
     * The abstract methods an interface may repeat from Object.
     */
    private static final Set<String> OF_OBJECT = Set.of("equals/1", "hashCode/0", "toString/0");

    private static final String LAMBDA_PREFIX = "lambda$";

    private final boolean closures;

    private final Predicate<JMethod> application;

    private final LeafMethods leaves = new LeafMethods();

    private final Map<JMethod, Boolean> takers = new IdentityHashMap<>();

    private final FunctionForwarders forwarders =
            new FunctionForwarders(FunctionSiteSelector::isFunctional);

    /**
     * @param mode        {@code functions} or {@code closures}
     * @param application whether a method is one of the application
     */
    public FunctionSiteSelector(ContextSelector delegate, String mode,
                                Predicate<JMethod> application) {
        super(delegate);
        this.application = application;
        this.closures = switch (mode) {
            case "functions" -> false;
            case "closures" -> true;
            default -> throw new ConfigException(
                    "function-site-contexts is functions or closures, not " + mode);
        };
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Context wrapped = delegate.selectContext(callSite, callee);
        return wrapped.getLength() > 0 ? wrapped : bySite(callSite, callee, wrapped);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        Context wrapped = delegate.selectContext(callSite, recv, callee);
        if (wrapped.getLength() > 0) {
            return wrapped;
        }
        if (isClosureMethod(callee) && isSite(recv.getContext())) {
            return split(callee, recv.getContext());
        }
        return bySite(callSite, callee, wrapped);
    }

    private Context bySite(CSCallSite callSite, JMethod callee, Context otherwise) {
        if (takesFunction(callee) || forwarders.contains(callee)
                && (application.test(callSite.getCallSite().getContainer())
                || handsOn(callSite))) {
            return split(callee, handsOn(callSite)
                    ? callSite.getContext() : factory.make(callSite.getCallSite()));
        }
        return isLambdaBody(callee) && handsOn(callSite)
                ? split(callee, callSite.getContext()) : otherwise;
    }

    /**
     * @return whether the caller runs under a call site this selector chose;
     * the wrapped selector may give other calls of the same method one too. For
     * a library's method that only hands functions on, its call site does as
     * well.
     */
    private boolean handsOn(CSCallSite callSite) {
        return isSite(callSite.getContext())
                && (isSplit(callSite.getCallSite().getContainer(), callSite.getContext())
                || isForwarderOfLibrary(callSite.getCallSite().getContainer()));
    }

    private boolean isForwarderOfLibrary(JMethod method) {
        return forwarders.contains(method) && !application.test(method);
    }

    private static boolean isSite(Context context) {
        return context.getLength() == 1 && context.getElementAt(0) instanceof Invoke;
    }

    private boolean takesFunction(JMethod method) {
        Boolean answer = takers.get(method);
        if (answer == null) {
            answer = application.test(method)
                    && (takesFunctionalInterface(method)
                    || closures && makesAnonymousOfArguments(method))
                    && !leaves.isLeaf(method);
            takers.put(method, answer);
        }
        return answer;
    }

    private static boolean takesFunctionalInterface(JMethod method) {
        return method.getParamTypes().stream().anyMatch(FunctionSiteSelector::isFunctional);
    }

    /**
     * @return whether this selector may have a context for calls of the
     * method, or of a lambda body, that tells the functions handed in apart
     */
    static boolean isAboutFunctions(JMethod method) {
        return method.getName().startsWith(LAMBDA_PREFIX) || takesFunctionalInterface(method)
                || makesAnonymousOfArguments(method);
    }

    private static boolean makesAnonymousOfArguments(JMethod method) {
        return method.getParamCount() > 0 && !method.isAbstract() && !method.isNative()
                && method.getIR().stmts().anyMatch(stmt ->
                stmt instanceof New made && isAnonymous(made.getRValue().getType()));
    }

    /**
     * @return whether the type is an interface with one abstract method
     */
    private static boolean isFunctional(Type type) {
        if (!(type instanceof ClassType classType) || !classType.getJClass().isInterface()) {
            return false;
        }
        Set<String> open = Sets.newSet();
        Set<String> closed = Sets.newSet();
        Deque<JClass> todo = new ArrayDeque<>(List.of(classType.getJClass()));
        while (!todo.isEmpty()) {
            JClass next = todo.remove();
            for (JMethod method : next.getDeclaredMethods()) {
                if (!method.isStatic()) {
                    (method.isAbstract() ? open : closed)
                            .add(method.getName() + "/" + method.getParamCount());
                }
            }
            todo.addAll(next.getInterfaces());
        }
        open.removeAll(closed);
        open.removeAll(OF_OBJECT);
        return open.size() == 1;
    }

    /**
     * @return whether the compiler named the class by a number alone
     */
    private static boolean isAnonymous(Type type) {
        String name = type.getName();
        int last = name.lastIndexOf('$');
        return last > 0 && last + 1 < name.length()
                && name.chars().skip(last + 1).allMatch(c -> c >= '0' && c <= '9');
    }

    private boolean isClosureMethod(JMethod method) {
        return closures && !method.isStatic() && application.test(method)
                && isAnonymous(method.getDeclaringClass().getType());
    }

    private boolean isLambdaBody(JMethod method) {
        return closures && method.getName().startsWith(LAMBDA_PREFIX)
                && application.test(method);
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        Context wrapped = delegate.selectHeapContext(method, obj);
        return closures && wrapped.getLength() == 0
                && isSite(method.getContext())
                && isSplit(method.getMethod(), method.getContext())
                && obj instanceof NewObj && isAnonymous(obj.getType())
                ? method.getContext() : wrapped;
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return false;
    }

    /**
     * Where the wrapped selector does not read the receiver, only a method
     * of an anonymous class does here.
     */
    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !isClosureMethod(callee)
                && delegate.isInstanceContextReceiverFree(callSite, callee);
    }
}
