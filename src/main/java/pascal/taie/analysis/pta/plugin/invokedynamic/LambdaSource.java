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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.util.Hashes;

import java.util.List;
import java.util.Objects;

/**
 * The invokedynamic that created a lambda functional object and the context
 * under which the lambda call edges on that object read its captured
 * variables: what a {@link LambdaCallEdge} carries beyond its call site and
 * callee. {@link LambdaAnalysis} interns one source per pair, so the call
 * sites and callees hold each lambda call edge as this shared source.
 * <p>
 * A call can also reach a lambda object as the receiver of a method
 * reference whose target is the lambda's functional method (a bound
 * {@code r1::run}, or an unbound {@code Runnable::run} applied to the lambda
 * object {@code r1}). The source of such an edge, a chained source
 * ({@link #chained}), also holds the {@link #getSamArgs() arguments} of that
 * call of the functional method, the ones the method reference passes to its
 * target, which the edge passes instead of the call site's. A chained source
 * holds up to two arguments in its own fields (no list per source; there
 * are tens of millions of them); its identity, hash code and the hash codes
 * of its edges are those of the argument list.
 */
sealed class LambdaSource implements LambdaEdgeSource {

    private final InvokeDynamic indy;

    private final Context context;

    /**
     * Cache of the interned shape {@link LambdaAnalysis} gives this source
     * under the option {@code lambda-shared-edges}; not part of the identity.
     */
    @Nullable
    private LambdaShape shape;

    LambdaSource(InvokeDynamic indy, Context context) {
        this.indy = indy;
        this.context = context;
    }

    /**
     * @return the chained source of (indy, context) with the arguments
     * {@code samArgs}, holding them in its own fields or its own copy.
     */
    static LambdaSource chained(InvokeDynamic indy, Context context, List<CSVar> samArgs) {
        return samArgs.size() <= InlineArgs.MAX_ARGS
                ? new InlineArgs(indy, context, samArgs)
                : new ListArgs(indy, context, samArgs);
    }

    InvokeDynamic getIndy() {
        return indy;
    }

    Context getContext() {
        return context;
    }

    /**
     * @return whether this is a chained source, with its own arguments.
     */
    boolean isChained() {
        return false;
    }

    /**
     * @return the number of arguments of this chained source.
     * @throws IllegalStateException if this source is not chained
     */
    int samArgCount() {
        throw new IllegalStateException("not a chained source: " + this);
    }

    /**
     * @return argument {@code i} of this chained source.
     * @throws IllegalStateException if this source is not chained
     */
    CSVar samArg(int i) {
        throw new IllegalStateException("not a chained source: " + this);
    }

    /**
     * @return whether this is a chained source with the arguments
     * {@code samArgs}, as {@link List#equals} compares them.
     */
    final boolean hasSamArgs(List<CSVar> samArgs) {
        if (!isChained() || samArgCount() != samArgs.size()) {
            return false;
        }
        for (int i = 0; i < samArgs.size(); ++i) {
            if (!samArg(i).equals(samArgs.get(i))) {
                return false;
            }
        }
        return true;
    }

    /**
     * @return the {@link List#hashCode} of the arguments of this chained
     * source.
     */
    final int samArgsHash() {
        int h = 1;
        for (int i = 0; i < samArgCount(); ++i) {
            h = 31 * h + samArg(i).hashCode();
        }
        return h;
    }

    /**
     * @return the arguments of the call of the functional method of this
     * source's lambda objects, when a method reference whose receiver they
     * are makes that call (a list made on each call for up to two
     * arguments); null if the call site calls them directly (the arguments
     * are then the call site's).
     */
    @Nullable
    @Override
    public List<CSVar> getSamArgs() {
        return null;
    }

    @Override
    public int capturedCount() {
        return indy.getArgs().size();
    }

    @Nullable
    LambdaShape getShape() {
        return shape;
    }

    void setShape(LambdaShape shape) {
        this.shape = shape;
    }

    @Override
    public Edge<CSCallSite, CSMethod> edge(CSCallSite callSite, CSMethod callee) {
        return new LambdaCallEdge(callSite, callee, this);
    }

    /**
     * @return the hash code of {@code edge(callSite, callee)}: the
     * {@link Edge} hash code of an {@link CallKind#OTHER} edge from
     * {@code callSite} to {@code callee}, combined by
     * {@link #edgeHashCode(int)}.
     */
    @Override
    public final int edgeHashCode(CSCallSite callSite, CSMethod callee) {
        return edgeHashCode(Hashes.hash(CallKind.OTHER, callSite, callee));
    }

    /**
     * @return the hash code of a lambda call edge of this source whose
     * {@link Edge} hash code is {@code edgeHash}.
     */
    @Override
    public final int edgeHashCode(int edgeHash) {
        int result = edgeHash;
        result = 31 * result + indy.hashCode();
        result = 31 * result + context.hashCode();
        if (isChained()) {
            result = 31 * result + samArgsHash();
        }
        return result;
    }

    @Override
    public final boolean equals(Object o) {
        if (this == o) {
            return true;
        }
        if (o == null || getClass() != o.getClass()) {
            return false;
        }
        LambdaSource that = (LambdaSource) o;
        if (!indy.equals(that.indy) || !context.equals(that.context)) {
            return false;
        }
        if (!isChained()) {
            return true;
        }
        if (samArgCount() != that.samArgCount()) {
            return false;
        }
        for (int i = 0; i < samArgCount(); ++i) {
            if (!samArg(i).equals(that.samArg(i))) {
                return false;
            }
        }
        return true;
    }

    @Override
    public final int hashCode() {
        int result = Hashes.hash(indy, context);
        return isChained() ? 31 * result + samArgsHash() : result;
    }

    @Override
    public final String toString() {
        return isChained()
                ? context + ":" + indy + " with " + getSamArgs()
                : context + ":" + indy;
    }

    /**
     * A direct source with the ordinal that {@link SiteSources} gave it, which
     * is not part of the identity; a negative one is none, which
     * {@link SiteSources} refuses.
     */
    static non-sealed class Direct extends LambdaSource {

        /**
         * The ordinal of a source that no {@link SiteSources} knows.
         */
        static final int NO_ORDINAL = -1;

        private final int ordinal;

        Direct(InvokeDynamic indy, Context context, int ordinal) {
            super(indy, context);
            this.ordinal = ordinal;
        }

        final int ordinal() {
            return ordinal;
        }
    }

    /**
     * A source that is not chained, with the body that
     * {@link LambdaCreationContexts} gave its lambda objects (a class of its
     * own so that the other sources hold no field for it).
     */
    static final class OfCreation extends Direct {

        private final Invoke site;

        private LambdaCreationContexts.@Nullable Body body;

        private boolean bodyKnown;

        @Nullable
        private Context rootContext;

        /**
         * @param site the invokedynamic call site of {@code indy}
         */
        OfCreation(InvokeDynamic indy, Context context, int ordinal, Invoke site) {
            super(indy, context, ordinal);
            this.site = site;
        }

        Invoke getSite() {
            return site;
        }

        boolean isBodyKnown() {
            return bodyKnown;
        }

        /**
         * @return the body, or null if there is none or it is not known.
         */
        LambdaCreationContexts.@Nullable Body getBody() {
            return body;
        }

        void setBody(LambdaCreationContexts.@Nullable Body body) {
            this.body = body;
            bodyKnown = true;
        }

        /**
         * @return the context that the static body of a creation refused as
         * nested is entered under (option
         * {@code lambda-creation-root-context}), or null if there is none.
         */
        @Nullable
        Context getRootContext() {
            return rootContext;
        }

        void setRootContext(Context rootContext) {
            this.rootContext = rootContext;
        }
    }

    /**
     * A chained source of up to {@link #MAX_ARGS} arguments, held in its
     * fields.
     */
    private static final class InlineArgs extends LambdaSource {

        private static final int MAX_ARGS = 2;

        private final int count;

        @Nullable
        private final CSVar arg0;

        @Nullable
        private final CSVar arg1;

        private InlineArgs(InvokeDynamic indy, Context context, List<CSVar> samArgs) {
            super(indy, context);
            count = samArgs.size();
            // no null argument, as List.copyOf of the list-holding sources
            arg0 = count > 0 ? Objects.requireNonNull(samArgs.get(0)) : null;
            arg1 = count > 1 ? Objects.requireNonNull(samArgs.get(1)) : null;
        }

        @Override
        boolean isChained() {
            return true;
        }

        @Override
        int samArgCount() {
            return count;
        }

        @Override
        CSVar samArg(int i) {
            CSVar arg = i == 0 ? arg0 : i == 1 ? arg1 : null;
            if (i >= count || arg == null) {
                throw new IndexOutOfBoundsException("argument " + i + " of " + count);
            }
            return arg;
        }

        @Override
        public List<CSVar> getSamArgs() {
            return switch (count) {
                case 0 -> List.of();
                case 1 -> List.of(samArg(0));
                default -> List.of(samArg(0), samArg(1));
            };
        }
    }

    /**
     * A chained source of more than {@link InlineArgs#MAX_ARGS} arguments,
     * held in its own immutable copy.
     */
    private static final class ListArgs extends LambdaSource {

        private final List<CSVar> samArgs;

        private ListArgs(InvokeDynamic indy, Context context, List<CSVar> samArgs) {
            super(indy, context);
            this.samArgs = List.copyOf(samArgs);
        }

        @Override
        boolean isChained() {
            return true;
        }

        @Override
        int samArgCount() {
            return samArgs.size();
        }

        @Override
        CSVar samArg(int i) {
            return samArgs.get(i);
        }

        @Override
        public List<CSVar> getSamArgs() {
            return samArgs;
        }
    }
}
