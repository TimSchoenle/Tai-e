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
import pascal.taie.analysis.pta.core.cs.context.LambdaCreation;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JMethod;

/**
 * Represents context sensitivity variants.
 */
public interface ContextSelector {

    /**
     * @return the empty context that does not contain any context elements.
     */
    Context getEmptyContext();

    /**
     * Selects contexts for static methods.
     *
     * @param callSite the (context-sensitive) call site.
     * @param callee   the callee.
     * @return the context for the callee.
     */
    Context selectContext(CSCallSite callSite, JMethod callee);

    /**
     * Selects contexts for instance methods.
     *
     * @param callSite the (context-sensitive) call site.
     * @param recv     the (context-sensitive) receiver object for the callee.
     * @param callee   the callee.
     * @return the context for the callee.
     */
    Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee);

    /**
     * Selects heap contexts for new-created abstract objects.
     *
     * @param method the (context-sensitive) method that contains the
     *               allocation site of the new-created object.
     * @param obj    the new-created object.
     * @return the heap context for the object.
     */
    Context selectHeapContext(CSMethod method, Obj obj);

    /**
     * Whether {@link #selectContext(CSCallSite, CSObj, JMethod)} never reads
     * its call site, so that its result is a function of the receiver object
     * and the callee alone. An analysis may then select the callee context of
     * a receiver object once and use it for every call site. The default is
     * {@code false}; a selector returns {@code true} only when this holds.
     *
     * @return whether the context of an instance call is independent of the
     * call site.
     */
    default boolean isInstanceContextCallSiteFree() {
        return false;
    }

    /**
     * Whether {@link #selectContext(CSCallSite, CSObj, JMethod)} gives the
     * same context for every receiver object at {@code callSite} calling
     * {@code callee}, so that a solver may select the context once for all
     * receiver objects of one call site and callee. The default is
     * {@code false}; a selector returns {@code true} only when this holds.
     * The solver may then leave out the selections for all receiver objects
     * but the first, so these must have no effect (create nothing and draw no
     * identity hash code), and a question right before the first selection
     * must have no effect that the selection itself would not have.
     *
     * @param callSite the (context-sensitive) call site.
     * @param callee   the callee.
     * @return whether the context of this instance call is independent of
     * the receiver object.
     */
    default boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return false;
    }

    /**
     * Whether the context of an instance call of {@code callee} on
     * {@code recv} at {@code callSite} holds {@code recv} alone in
     * {@code this}, so that a solver may read the callee's own field load on
     * {@code recv} at the call site, in the caller's context, instead of
     * passing the callee's result out of that context (pta option
     * {@code getter-inlining}) without changing any points-to set outside
     * the callee. A selector answers {@code true} only if both hold:
     * <ul>
     * <li>{@link #selectContext(CSCallSite, CSObj, JMethod)} gives
     * {@code callee} at {@code callSite} a context that is not the empty
     * context, for every receiver object;</li>
     * <li>no CS object but {@code recv} reaches {@code this} of
     * {@code callee} in the context {@code c} it gives {@code recv}. The
     * analysis passes a receiver object to {@code this} only in the context
     * this selector selects for it (the solver's calls and the lambda,
     * reflection and plugin calls ask the selector) or in the empty context
     * (entry points), so a selector shows this from the contexts it
     * selects: {@code c} is a receiver object with its whole heap context,
     * and every CS object of that abstract object has a heap context this
     * selector selected (object contexts with a heap limit below the method
     * limit, for an allocation-site object or an entry object, see
     * {@link KLimitingSelector#isReceiverWholeInContext}).</li>
     * </ul>
     * A call-site context does not qualify: it holds the receiver objects of
     * its call site from every caller context it cuts off, so the call's
     * result in one caller context gets the fields of receivers of another,
     * and that difference flows on into other methods.
     * The default is {@code false}.
     *
     * @param callSite the (context-sensitive) call site.
     * @param recv     the (context-sensitive) receiver object.
     * @param callee   the callee.
     * @return whether the context of this instance call holds {@code recv}
     * alone.
     */
    default boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                   JMethod callee) {
        return false;
    }

    /**
     * Selects the context of the lambda body {@code callee}, a static method
     * (whose parameters are all captured variables unless the option has the
     * value {@code all-static}), for its calls through the
     * lambda objects of {@code creation}, whatever the call site (pta option
     * {@code lambda-creation-contexts}). The answer is this selector's context
     * of the one element {@code creation}, or null (the default) for
     * {@link #selectContext(CSCallSite, JMethod)}. A selector answers it only
     * if
     * <ul>
     * <li>the context of a static callee is its caller's, or does not read
     * the caller's, for every caller context that {@code callee} gets;
     * <li>the context of an instance callee reads neither its caller's
     * context nor the heap context of the receiver;
     * <li>a heap context does not read the context of the method.
     * </ul>
     * and never for a callee that it always puts under the empty context
     * (outside of its scope, an effect-free leaf): that body must stay there.
     * Otherwise the option could add facts (with {@code all-static} it adds
     * the merge of the free parameters over the calls of a creation anyway).
     *
     * @param creation the creation of the lambda objects.
     * @param callee   the lambda body.
     * @return the creation context, or null if the body has none.
     */
    @Nullable
    default Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return null;
    }
}
