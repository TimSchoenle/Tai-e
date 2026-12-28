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
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.context.ContextFactory;
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.context.TrieContext;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.config.ConfigException;
import pascal.taie.language.classes.JMethod;

import java.util.Collections;
import java.util.IdentityHashMap;
import java.util.Map;
import java.util.Set;

/**
 * A selector that gives some calls contexts of its own and leaves every other
 * call to the selector it wraps. A context only splits the analysis of a
 * method: the result holds every fact of a real execution, whichever calls
 * are split.
 * <p>
 * Contexts come from the wrapped selector's {@link TrieContext} factory, so
 * the contexts of both compare by identity as one factory's.
 * <p>
 * It counts what it splits, and an option that splits nothing is an error
 * ({@link #requireEffect}), not a silent no-op.
 */
public abstract class SplittingSelector implements ContextSelector {

    private static final Logger logger = LoggerFactory.getLogger(SplittingSelector.class);

    protected final ContextSelector delegate;

    protected final ContextFactory<Object> factory;

    /**
     * The contexts this selector gave each method it split.
     */
    private final Map<JMethod, Set<Context>> split = new IdentityHashMap<>();

    /**
     * @param delegate the selector of every call that is not split
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    protected SplittingSelector(ContextSelector delegate) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
    }

    /**
     * Records that this selector, not the wrapped one, chose the context.
     *
     * @return {@code context}
     */
    protected final Context split(JMethod callee, Context context) {
        split.computeIfAbsent(callee, m -> Collections.newSetFromMap(new IdentityHashMap<>()))
                .add(context);
        return context;
    }

    /**
     * @return whether this selector, not the wrapped one, chose the context
     * for the method. Only the pair is the same in every order of the
     * analysis: another call of the method may have a context of the wrapped
     * selector, and may come first or last.
     */
    protected final boolean isSplit(JMethod method, Context context) {
        return split.getOrDefault(method, Set.of()).contains(context);
    }

    /**
     * @return the methods of which this selector chose a context, once the
     * analysis has finished
     */
    protected final Set<JMethod> splitMethods() {
        return Collections.unmodifiableSet(split.keySet());
    }

    /**
     * To be called when the analysis has finished: logs how many methods were
     * split into how many contexts.
     *
     * @param option the option that asked for this selector
     * @throws ConfigException if no method was split
     */
    public void requireEffect(String option) {
        logger.info("{}: {} methods split into {} contexts", option, split.size(),
                split.values().stream().mapToInt(Set::size).sum());
        if (split.isEmpty()) {
            throw new ConfigException(option + " splits no method of the program");
        }
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return delegate.selectContext(callSite, callee);
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        return delegate.selectHeapContext(method, obj);
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    /**
     * Never: an object may get its heap context here, which the answer of the
     * wrapped selector does not know of.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return false;
    }

    @Nullable
    @Override
    public Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return delegate.selectLambdaBodyContext(creation, callee);
    }
}
