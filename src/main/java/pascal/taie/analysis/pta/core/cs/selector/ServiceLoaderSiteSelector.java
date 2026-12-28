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
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Sets;

import java.util.Collection;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;

/**
 * Contexts that keep the {@code java.util.ServiceLoader} objects of
 * different places apart (pta option {@code service-loader-site-contexts}),
 * the contexts of the wrapped selector for every other call.
 * <p>
 * Under one context, the providers loaded for every service reach every
 * ServiceLoader object. Under this selector the code of ServiceLoader runs
 * once for each place that makes such objects, so the plugin that gives the
 * provider classes can give each place those of its own services
 * ({@link #isLoaderContext}). A context only splits the analysis of a
 * method: the result holds every fact of a real execution, as under any
 * selector. No premise.
 * <p>
 * The rules; a <i>loader context</i> has the type ServiceLoader
 * and the element or elements that name the place:
 * <ul>
 * <li>a static method of ServiceLoader that returns a ServiceLoader
 * ({@code load}, {@code loadInstalled}) is analysed under its call site,
 * also a reflective one; not at an {@code invokedynamic}, whose call site
 * stands for the calls of other places. Where the calling method runs
 * under a <i>caller context</i> of the wrapped selector (below), the place
 * is the element of that context and the call site;</li>
 * <li>an instance method that ServiceLoader or a class nested in it
 * declares, called on a ServiceLoader that {@code Constructor.newInstance}
 * made, is analysed under that object;</li>
 * <li>an object of ServiceLoader or of a class nested in it that is made in
 * a method under a loader context has this context as its heap context, every
 * other object there the empty one, the collections and arrays too: one that
 * escapes takes nearly every object, and each place would hold its own copy
 * of all of them. So the provider objects that the loaders of one place keep
 * in their lists meet those of every other place, and so do the provider
 * names read from the services files, with the strings of other collections;
 * the provider classes that the plugin gives the places do not;</li>
 * <li>an instance method of these classes called on an object of an
 * allocation site with a loader context as its heap context is analysed
 * under that context;</li>
 * <li>everything else is the wrapped selector's, with the empty context in
 * place of a context of this selector where the wrapped selector hands on
 * the caller's.</li>
 * </ul>
 * A place can also take the services it loads from a collection (the
 * registry of {@code javax.imageio} loads each key of a map), and under one
 * context the elements of every collection meet. So the collections of such
 * a class get a <i>collection context</i> each ({@link #collectionOwners}):
 * an object of a collection class that the code of the class allocates is
 * analysed under this object, one that it gets from a static method of a
 * collection class ({@code List.of}) under this call. An object of a
 * collection class and an array made under a collection context have it as
 * their heap context, every other object there the empty one. An instance
 * method of a collection class called on an object of an allocation site
 * with such a heap context is analysed under that context, and so is a
 * static method of a collection class that the code of a collection class
 * calls there (an array copy). A collection that a static initializer of a
 * collection class makes gets no context of this selector, whoever uses it:
 * every list of {@code List.of} can be the one empty list as far as the
 * analysis sees, so a class that iterates over such a list, as the registry of
 * {@code javax.imageio} does, can take the elements of other lists as its
 * services.
 * <p>
 * A caller context is one of {@link MethodUtilSiteSelector}: the reflective
 * call in the trampoline of {@code sun.reflect.misc.MethodUtil} is one call
 * site for every caller of {@code MethodUtil.invoke}, and by that call site
 * alone the loaders of all of them would be of one place: the services one
 * caller passes would be asked for where another one uses its result. The
 * wrapped selector already analyses that call once per direct call of
 * {@code MethodUtil.invoke}, so the place is split the same way. Nothing is assumed for this: each call of a static
 * method of ServiceLoader that a real execution makes there is made under
 * the context of its own caller, gets the arguments of that caller and
 * returns to it, so its loader is of that caller's place, whose services
 * hold the one it was made for. A call under any other context keeps the
 * place of the call site alone.
 * <p>
 * So the code of ServiceLoader runs under a loader context {@code c} only on
 * objects made under {@code c}, and the constructors of the ServiceLoader
 * objects among them ran under {@code c} too.
 */
public final class ServiceLoaderSiteSelector implements ContextSelector {

    private static final Logger logger = LoggerFactory.getLogger(ServiceLoaderSiteSelector.class);

    public static final String LOADER = "java.util.ServiceLoader";

    private static final String COLLECTION_PACKAGE = "java.util.";

    private final ContextSelector delegate;

    private final ContextFactory<Object> factory;

    /**
     * The first element of each context of this selector, the type
     * ServiceLoader, before the call site (or two of them) or object. The call-site, object
     * and type selectors use types only in contexts of types alone, so no
     * context of one of these is equal to a context of this one.
     * {@link GuidedSelector} mixes kinds and cannot read these contexts;
     * the two are not combined.
     */
    private final ClassType mark;

    /**
     * The outermost classes of package java.util that are or enclose a
     * collection class: their code, with that of the classes they enclose,
     * is the code of collections (iterators, map entries).
     */
    private final Set<String> collectionHosts;

    /**
     * The classes whose collections get a context each.
     */
    private final Set<JClass> collectionOwners;

    /**
     * Whether an object was made by a reflective call of a constructor.
     */
    private final Predicate<Obj> reflectivelyMade;

    /**
     * Whether a context of the wrapped selector names, by its one element,
     * the caller its calls are made for.
     */
    private final Predicate<Context> callerContexts;

    /**
     * @param delegate         the selector of every other call
     * @param hierarchy        the classes of the world
     * @param reflectivelyMade whether an object was made by a reflective
     *                         call of a constructor of its class, so that the
     *                         call graph has the constructor call on it
     * @param elementLoaders   the names of the classes that load the
     *                         services they take from a collection
     * @param callerContexts   whether a context of the delegate names, by
     *                         its one element, the caller that the calls
     *                         under it are made for
     * @throws IllegalArgumentException if the delegate's empty context is
     *                                  not that of a {@link TrieContext}
     *                                  factory
     */
    public ServiceLoaderSiteSelector(ContextSelector delegate, ClassHierarchy hierarchy,
                                     Predicate<Obj> reflectivelyMade, Collection<String> elementLoaders,
                                     Predicate<Context> callerContexts) {
        this.delegate = delegate;
        this.factory = TrieContext.Factory.sharing(delegate.getEmptyContext());
        ContainerReceiverSelector containers = new ContainerReceiverSelector(delegate, hierarchy);
        this.collectionHosts = hierarchy.allClasses().filter(containers::isContainerClass)
                .map(ServiceLoaderSiteSelector::outermostName).collect(Collectors.toUnmodifiableSet());
        this.collectionOwners = collectionOwners(hierarchy, elementLoaders);
        this.reflectivelyMade = reflectivelyMade;
        this.callerContexts = callerContexts;
        this.mark = Objects.requireNonNull(hierarchy.getJREClass(LOADER), LOADER).getType();
        logger.info("service-loader-site-contexts: the collections of {} are kept apart",
                collectionOwners.stream().map(JClass::getName).sorted().toList());
    }

    /**
     * @return whether {@code context} is a loader context: the ServiceLoader
     * code under it runs only on ServiceLoader objects whose constructors
     * ran under it
     */
    public boolean isLoaderContext(Context context) {
        if (!isOwn(context)) {
            return false;
        }
        Object place = context.getElementAt(context.getLength() - 1);
        return place instanceof Invoke invoke ? isLoaderCall(invoke) : isLoader((Obj) place);
    }

    /**
     * @return whether a context of this selector with the place
     * {@code invoke} is a loader context. A reflective call of ServiceLoader
     * does not name it; a call that gives a collection context is a direct
     * one of a method of a collection class.
     */
    private boolean isLoaderCall(Invoke invoke) {
        JMethod named = invoke.getMethodRef().resolveNullable();
        return named == null || isLoaderFactory(named) || !isCollectionCode(named.getDeclaringClass());
    }

    /**
     * @return the loader context of the ServiceLoader objects that a static
     * method of ServiceLoader called at {@code callSite} makes
     */
    private Context loaderContext(CSCallSite callSite) {
        Context caller = callSite.getContext();
        // the caller comes first: no call of MethodUtil.invoke is a call of
        // ServiceLoader, so this is no context [mark, e] or an extension of one
        return callerContexts.test(caller)
                ? factory.make(mark, caller.getElementAt(0), callSite.getCallSite())
                : factory.make(mark, callSite.getCallSite());
    }

    /**
     * @return whether {@code context} is one of this selector: the mark and
     * the place, or the mark, the element of a caller context and the call
     * site. It is read from the elements, so that no choice depends on what
     * the analysis met before.
     */
    private boolean isOwn(Context context) {
        int length = context.getLength();
        return (length == 2 || length == 3 && callerContexts.test(factory.make(context.getElementAt(1))))
                && context.getElementAt(0) == mark && !(context.getElementAt(1) instanceof Type);
    }

    /**
     * The classes {@code elementLoaders} and their superclasses, which can
     * hold the collection. The choice only decides where the analysis is
     * split.
     */
    private static Set<JClass> collectionOwners(ClassHierarchy hierarchy, Collection<String> elementLoaders) {
        Set<JClass> owners = Sets.newSet();
        for (String name : elementLoaders) {
            for (JClass c = hierarchy.getClass(name); c != null && c.getSuperClass() != null; c = c.getSuperClass()) {
                if (!isOfLoader(c)) {
                    owners.add(c);
                }
            }
        }
        return owners;
    }

    private static boolean isLoaderFactory(JMethod callee) {
        return callee.isStatic() && callee.getDeclaringClass().getName().equals(LOADER)
                && callee.getReturnType().getName().equals(LOADER);
    }

    private static String outermostName(JClass jclass) {
        String name = jclass.getName();
        int nested = name.indexOf('$');
        return nested < 0 ? name : name.substring(0, nested);
    }

    private boolean isCollectionCode(JClass jclass) {
        return jclass.getName().startsWith(COLLECTION_PACKAGE) && collectionHosts.contains(outermostName(jclass));
    }

    private static boolean isOfLoader(JClass jclass) {
        String name = jclass.getName();
        return name.startsWith(LOADER) && (name.length() == LOADER.length() || name.charAt(LOADER.length()) == '$');
    }

    private static boolean isOfLoader(Type type) {
        return type instanceof ClassType classType && isOfLoader(classType.getJClass());
    }

    /**
     * @return whether an object of {@code type} is an array or an object of a
     * class of the collection code
     */
    private boolean isOfCollection(Type type) {
        return type instanceof ArrayType
                || type instanceof ClassType classType && isCollectionCode(classType.getJClass());
    }

    private boolean isCovered(JClass jclass) {
        return isOfLoader(jclass) || isCollectionCode(jclass);
    }

    private static boolean isLoader(Obj obj) {
        return obj.getType().getName().equals(LOADER);
    }

    /**
     * @return whether a collection that is this object has a context of its
     * own: one that an owner made
     */
    private boolean hasCollectionContext(Obj obj) {
        return obj.getContainerMethod().filter(method -> collectionOwners.contains(method.getDeclaringClass()))
                .isPresent();
    }

    private boolean isMadeByCollectionCode(Obj obj) {
        return obj.getContainerMethod().filter(method -> isCollectionCode(method.getDeclaringClass())).isPresent();
    }

    private Context withoutOwn(Context context) {
        return isOwn(context) ? getEmptyContext() : context;
    }

    @Override
    public Context getEmptyContext() {
        return delegate.getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        Invoke invoke = callSite.getCallSite();
        if (isLoaderFactory(callee) && !invoke.isDynamic()) {
            return loaderContext(callSite);
        }
        if (isCollectionCode(callee.getDeclaringClass()) && !invoke.isDynamic()) {
            JClass caller = invoke.getContainer().getDeclaringClass();
            if (isOwn(callSite.getContext()) && isCollectionCode(caller)) {
                return callSite.getContext();
            }
            if (collectionOwners.contains(caller) && callee == invoke.getMethodRef().resolveNullable()) {
                return factory.make(mark, invoke);
            }
        }
        return withoutOwn(delegate.selectContext(callSite, callee));
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        if (isCovered(callee.getDeclaringClass())) {
            Obj obj = recv.getObject();
            if (obj instanceof NewObj) {
                if (isOwn(recv.getContext())) {
                    return recv.getContext();
                }
                if (isCollectionCode(callee.getDeclaringClass()) && hasCollectionContext(obj)) {
                    return factory.make(mark, obj);
                }
            } else if (isOfLoader(callee.getDeclaringClass()) && isLoader(obj) && reflectivelyMade.test(obj)) {
                return factory.make(mark, obj);
            }
        }
        return withoutOwn(delegate.selectContext(callSite, recv, callee));
    }

    @Override
    public Context selectHeapContext(CSMethod method, Obj obj) {
        Context context = method.getContext();
        if (!isOwn(context)) {
            return delegate.selectHeapContext(method, obj);
        }
        Type type = obj.getType();
        boolean kept = isLoaderContext(context) ? isOfLoader(type) : isOfCollection(type);
        return kept ? context : getEmptyContext();
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return delegate.isInstanceContextCallSiteFree();
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return !isCovered(callee.getDeclaringClass())
                && delegate.isInstanceContextReceiverFree(callSite, callee);
    }

    /**
     * Never for a receiver under a context of this selector, which holds
     * every object of its place; otherwise the delegate's.
     */
    @Override
    public boolean isInstanceContextReceiverExact(CSCallSite callSite, CSObj recv,
                                                  JMethod callee) {
        return !isOwn(recv.getContext()) && !isCovered(callee.getDeclaringClass())
                && !hasCollectionContext(recv.getObject()) && !isMadeByCollectionCode(recv.getObject())
                && delegate.isInstanceContextReceiverExact(callSite, recv, callee);
    }

    @Override
    public @Nullable Context selectLambdaBodyContext(LambdaCreation creation, JMethod callee) {
        return isLoaderFactory(callee) || isCollectionCode(callee.getDeclaringClass())
                ? null : delegate.selectLambdaBodyContext(creation, callee);
    }
}
