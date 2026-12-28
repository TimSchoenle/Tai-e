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
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayDeque;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;
import java.util.function.Predicate;

/**
 * One object per call of a static maker (pta option
 * {@code maker-result-types}), the contexts of the wrapped selector for
 * everything else.
 * <p>
 * A helper such as {@code static Map newMap() { return new HashMap(); }}
 * allocates at one site, so all its callers share one abstract object. A
 * maker is a static method with a body that returns an object of a named type
 * (or a subtype) which it allocates itself, or which a maker returns to it;
 * makers are found from their code, not by name. The rules:
 * <ul>
 * <li>a call of a maker that the wrapped selector analyses under the empty
 * context is analysed under the caller's context when the caller is a maker
 * with a context (a chain of makers has the one call site outside of it),
 * else under its call site when a method of the application class path
 * ({@link ApplicationMethods}) makes the call; the
 * calls libraries make for themselves stay together;</li>
 * <li>an object of a named type allocated in a maker gets the last element of
 * the maker's context as heap context: a call site, or the receiver of the
 * method that calls the maker if the wrapped selector passes it on. If that
 * element is a creation, the wrapped selector decides;</li>
 * <li>everything else is the wrapped selector's.</li>
 * </ul>
 * A context only splits the analysis of a method, so the result holds every
 * fact of a real execution as under any selector.
 * <p>
 * The heap contexts this selector adds are single elements that hold no
 * context: call sites and abstract objects, so there are finitely many. A
 * maker can be the body of a lambda and run under its creation context, which
 * holds a context itself ({@link LambdaCreation}): that one never becomes a
 * heap context, from where it could come into the context of a later creation
 * and so on without end.
 * <p>
 * Contexts come from the wrapped selector's {@link TrieContext} factory,
 * whose empty context is shared, so the two selectors' contexts compare by
 * identity as one factory's.
 */
public final class MakerSiteSelector implements ContextSelector {

    /**
     * The name of the option of the pointer analysis.
     */
    public static final String OPTION = "maker-result-types";

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    private final ClassHierarchy hierarchy;

    private final Predicate<JMethod> application;

    private final List<JClass> madeClasses;

    private final Map<Type, Boolean> madeTypes = Maps.newMap();

    /**
     * Whether each method asked so far is a maker.
     */
    private final Map<JMethod, Boolean> makers = Maps.newMap();

    /**
     * Whether an object got a heap context from this selector.
     */
    private boolean applied;

    /**
     * @param delegate  the selector of every other call and object
     * @param hierarchy the class hierarchy of the analysed program
     * @param typeNames the names of the classes whose objects, and those of
     *                  their subclasses, are told apart
     * @param application whether a method is one of the application, whose
     *                  calls of makers are split
     * @throws ConfigException          if the analysed program has no class
     *                                  of a name
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public MakerSiteSelector(ContextSelector delegate, ClassHierarchy hierarchy,
                             List<String> typeNames, Predicate<JMethod> application) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
        this.hierarchy = hierarchy;
        this.application = application;
        this.madeClasses = typeNames.stream().map(name -> {
            JClass made = hierarchy.getClass(name);
            if (made == null) {
                throw new ConfigException(OPTION + ": the analysed program has no class " + name);
            }
            return made;
        }).toList();
    }

    /**
     * To be called when the analysis has ended.
     *
     * @throws ConfigException if no object got a heap context: the option
     *                         changed nothing
     */
    public void requireApplied() {
        if (!applied) {
            throw new ConfigException(OPTION + " changed nothing: no maker of " + madeClasses
                    + " was analysed under a call site of the application or under a context"
                    + " of its own");
        }
    }

    private boolean isMadeType(Type type) {
        Boolean answer = madeTypes.get(type);
        if (answer == null) {
            answer = type instanceof ClassType classType && madeClasses.stream().anyMatch(
                    made -> hierarchy.isSubclass(made, classType.getJClass()));
            madeTypes.put(type, answer);
        }
        return answer;
    }

    /**
     * @return whether {@code method} is a maker: one of the static methods
     * whose results it returns, itself included, returns its own allocation
     */
    boolean isMaker(JMethod method) {
        Boolean answer = makers.get(method);
        if (answer == null) {
            answer = false;
            Set<JMethod> seen = Sets.newHybridSet();
            Deque<JMethod> open = new ArrayDeque<>();
            seen.add(method);
            open.add(method);
            while (!answer && !open.isEmpty()) {
                JMethod next = open.poll();
                answer = next.isStatic() && !next.isNative()
                        && next.getReturnType() instanceof ClassType
                        && returnsMade(next.getIR(), callee -> {
                            if (seen.add(callee)) {
                                open.add(callee);
                            }
                        });
            }
            makers.put(method, answer);
        }
        return answer;
    }

    /**
     * @param callees takes the static methods whose results the body returns
     * @return whether the body returns an object of a named type that it
     * allocates
     */
    private boolean returnsMade(IR ir, Consumer<JMethod> callees) {
        Set<Var> returned = Sets.newHybridSet(ir.getReturnVars());
        boolean grew = true;
        while (grew) {
            grew = false;
            for (Stmt stmt : ir) {
                if (stmt instanceof Copy copy && returned.contains(copy.getLValue())) {
                    grew |= returned.add(copy.getRValue());
                } else if (stmt instanceof Cast cast && returned.contains(cast.getLValue())) {
                    grew |= returned.add(cast.getRValue().getValue());
                }
            }
        }
        for (Stmt stmt : ir) {
            if (stmt instanceof New allocation) {
                if (returned.contains(allocation.getLValue())
                        && isMadeType(allocation.getRValue().getType())) {
                    return true;
                }
            } else if (stmt instanceof Invoke call && call.getResult() != null
                    && returned.contains(call.getResult())
                    && call.getInvokeExp() instanceof InvokeStatic) {
                JMethod callee = call.getMethodRef().resolveNullable();
                if (callee != null) {
                    callees.accept(callee);
                }
            }
        }
        return false;
    }

    /**
     * @return whether {@code obj} is an object of a named type allocated in a
     * maker
     */
    private boolean isMade(Obj obj) {
        return obj instanceof NewObj && isMadeType(obj.getType())
                && obj.getContainerMethod().filter(this::isMaker).isPresent();
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Context context = delegate.selectContext(callSite, callee);
        if (context.getLength() > 0 || !isMaker(callee)) {
            return context;
        }
        JMethod caller = callSite.getCallSite().getContainer();
        if (endsWithoutCreation(callSite.getContext()) && isMaker(caller)) {
            return callSite.getContext();
        }
        if (!application.test(caller)) {
            return context;
        }
        return factory.make(callSite.getCallSite());
    }

    private static boolean endsWithoutCreation(Context context) {
        int length = context.getLength();
        return length > 0 && !(context.getElementAt(length - 1) instanceof LambdaCreation);
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        return delegate.selectContext(callSite, recv, callee);
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        if (isMade(obj) && endsWithoutCreation(method.getContext())) {
            applied = true;
            return factory.makeLastK(method.getContext(), 1);
        }
        return delegate.selectHeapContext(method, obj);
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
     * Not for an object of a maker, which has CS objects under heap contexts
     * this selector chose; otherwise the delegate's answer.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return !isMade(recv.getObject())
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    /**
     * None for a creation in a maker, which runs under contexts of this
     * selector; any other body's is the delegate's.
     */
    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return isMaker(creation.site().getContainer())
                ? null : delegate.selectLambdaBodyContext(creation, callee);
    }
}
