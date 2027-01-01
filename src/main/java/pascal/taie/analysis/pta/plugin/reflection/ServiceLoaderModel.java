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

package pascal.taie.analysis.pta.plugin.reflection;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.selector.PrivilegedSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.ServiceLoaderSiteSelector;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.frontend.java.closedworld.ServiceProviders;
import pascal.taie.ir.IR;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Return;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;

/**
 * Option {@code service-loader-providers}: the classes that
 * {@code java.util.ServiceLoader} loads by the names of its configuration
 * (no premise; adds facts only). The world has the providers of
 * {@link ServiceProviders} as roots; this model gives the two JDK calls that
 * load a provider class by its name, {@code Class.forName(Module, String)} in
 * {@code ServiceLoader#loadProvider} (the providers of the module
 * descriptors) and {@code Class.forName(String, boolean, ClassLoader)} in
 * {@code ServiceLoader$LazyClassPathLookupIterator#nextProviderClass} (the
 * providers of {@code META-INF/services}), the Class objects of the
 * providers registered for the services: the Class objects stored in
 * {@code ServiceLoader.service} (its constructors are its only writers: a
 * private final field), read from the argument of an identity call that
 * stores it ({@link #identitySource}). A bounded unknown Class object
 * ({@link ForNameGuards}) gives the providers of the services that can be its
 * bound or a subtype of it ({@link #providersBoundedBy}); any other Class
 * object that names no class gives every provider. The reflection models
 * then make the provider objects
 * (getConstructor and Constructor.newInstance, or the static
 * {@code provider()} method).
 * <p>
 * With option {@code service-loader-world-services} the providers of a
 * service that no class of the world names are not in the world and get no
 * object; an unknown or bounded unknown service that could be one of them is
 * reported with their names ({@link #warnLeftOut}).
 * <p>
 * Both calls get the providers of both kinds of configuration (a superset of
 * either), and every site gets the providers of every service seen at any
 * ServiceLoader object (a superset of the service of its own object). With
 * option {@code service-loader-site-contexts} a site under a loader context
 * of {@link ServiceLoaderSiteSelector} gets only the providers of the
 * services seen under that context: the site runs there only for
 * ServiceLoader objects whose constructors ran there, and the constructors
 * are the only writers of {@code service}. A site under any other context
 * still gets those of every service seen. A provider counts as missing only
 * where a site asks for it ({@link Place}).
 * Stands down with one log line, giving no fact, when the world holds no
 * providers (the option was not in the {@code -a pta} options when the world
 * was built, or their reading stood down) or a JDK anchor is missing or not
 * of the expected shape.
 */
final class ServiceLoaderModel implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(ServiceLoaderModel.class);

    static final String SERVICE_LOADER = "java.util.ServiceLoader";

    /**
     * The key of the result that holds the names of the providers of the
     * services seen that are not classes of the world. The seen services are
     * a superset of those a ServiceLoader is made for, so an empty set means
     * that no provider is missing. With option
     * {@code service-loader-site-contexts} only the services of ServiceLoader
     * objects that are asked for a provider count.
     */
    static final String LEFT_OUT_KEY = "service-loader-left-out-providers";

    static final String LOAD_PROVIDER = "<java.util.ServiceLoader: java.util.ServiceLoader$Provider"
            + " loadProvider(jdk.internal.module.ServicesCatalog$ServiceProvider)>";

    static final String NEXT_PROVIDER_CLASS = "<java.util.ServiceLoader$LazyClassPathLookupIterator:"
            + " java.lang.Class nextProviderClass()>";

    static final String FOR_NAME_OF_MODULE = InferenceModel.FOR_NAME_OF_MODULE;

    static final String FOR_NAME_OF_LOADER =
            "<java.lang.Class: java.lang.Class forName(java.lang.String,boolean,java.lang.ClassLoader)>";

    /**
     * The anchor signatures, replaced by tests (stand-down checks); {@code null}: the JDK ones.
     */
    private static @Nullable List<String> testAnchors;

    private final Solver solver;

    private final MetaObjHelper helper;

    private final ServiceProviders providers;

    private final ClassHierarchy hierarchy;

    /**
     * The anchor method of each loading call and the result variable of that call.
     */
    private final Map<JMethod, Var> sites;

    /**
     * The variables that ServiceLoader's constructors store into
     * {@code service}, each traced back by {@link #identitySource}.
     */
    private final Set<Var> serviceVars;

    /**
     * The selector that keeps the ServiceLoader objects of different places
     * apart, or {@code null}: every site gets every service.
     */
    private final @Nullable ServiceLoaderSiteSelector selector;

    /**
     * All ServiceLoader objects together: every service seen, and the sites
     * that can run for any of them.
     */
    private final Place all = new Place(null);

    /**
     * The ServiceLoader objects of each loader context.
     */
    private final Map<Context, Place> places = Maps.newLinkedHashMap();

    /**
     * The services seen for some ServiceLoader objects, and the sites that
     * load the providers of these.
     */
    private static final class Place {

        /**
         * The loader context of the objects, {@code null} for all objects.
         */
        private final @Nullable Context context;

        private final Set<String> services = Sets.newSet();

        private boolean unknownService;

        /**
         * The bounds of the bounded unknown services seen so far.
         */
        private final Set<JClass> bounds = Sets.newSet();

        /**
         * The provider classes of the services so far, in their order of
         * arrival.
         */
        private final List<JClass> given = new ArrayList<>();

        private final Set<JClass> givenSet = Sets.newSet();

        /**
         * The context and result variable of each reached anchor method.
         */
        private final List<Context> siteContexts = new ArrayList<>();

        private final List<Var> siteResults = new ArrayList<>();

        /**
         * The provider names of no class in the world (a phantom one has no
         * code either).
         */
        private final Set<String> absent = Sets.newSet();

        private Place(@Nullable Context context) {
            this.context = context;
        }
    }

    private ServiceLoaderModel(Solver solver, MetaObjHelper helper, ServiceProviders providers,
                               Map<JMethod, Var> sites, Set<Var> serviceVars) {
        this.solver = solver;
        this.selector = PrivilegedSiteSelector.inside(solver.getContextSelector())
                instanceof ServiceLoaderSiteSelector s ? s : null;
        this.helper = helper;
        this.providers = providers;
        this.hierarchy = solver.getHierarchy();
        this.sites = sites;
        this.serviceVars = serviceVars;
    }

    /**
     * The only services whose providers are given, set by tests to keep the
     * analysed JDK's own services (whose providers draw in much of the JDK)
     * out of small fixtures; {@code null}: every service.
     */
    private static @Nullable Set<String> testServices;

    static void setTestAnchors(@Nullable List<String> anchors) {
        testAnchors = anchors;
    }

    static void setTestServices(@Nullable Set<String> services) {
        testServices = services;
    }

    /**
     * @return the model, or {@code null} when it stands down (logged)
     */
    static @Nullable ServiceLoaderModel of(Solver solver, MetaObjHelper helper) {
        Setup setup = setup(solver, helper);
        if (setup.standDownReason() != null) {
            logger.warn("service-loader-providers stands down: {}", setup.standDownReason());
        }
        return setup.model();
    }

    /**
     * The model, or the reason it stands down.
     */
    record Setup(@Nullable ServiceLoaderModel model, @Nullable String standDownReason) {
    }

    /**
     * @return the model, or the reason it stands down (not logged)
     */
    static Setup setup(Solver solver, MetaObjHelper helper) {
        if (!World.get().hasResult(ServiceProviders.RESULT_KEY)) {
            return standDown("the world holds no service providers (the option was not in the"
                    + " -a pta options when the world was built)");
        }
        ServiceProviders providers = World.get().getResult(ServiceProviders.RESULT_KEY);
        if (providers.isStandingDown()) {
            return standDown("reading the providers stood down: " + providers.standDownReason());
        }
        ClassHierarchy hierarchy = solver.getHierarchy();
        List<String> anchors = testAnchors != null ? testAnchors : List.of(LOAD_PROVIDER, NEXT_PROVIDER_CLASS);
        List<String> forNames = List.of(FOR_NAME_OF_MODULE, FOR_NAME_OF_LOADER);
        Map<JMethod, Var> sites = Maps.newMap();
        for (int i = 0; i < anchors.size(); i++) {
            String anchor = anchors.get(i);
            JMethod method = hierarchy.getMethod(anchor);
            if (method == null || method.isAbstract() || method.isNative()) {
                return standDown("anchor " + anchor + " is missing");
            }
            Var result = loadingResult(method.getIR(), forNames.get(i));
            if (result == null) {
                return standDown("anchor " + anchor + " has not exactly one call of "
                        + forNames.get(i) + " with a result");
            }
            sites.put(method, result);
        }
        Set<Var> serviceVars = serviceVars(hierarchy);
        if (serviceVars.isEmpty()) {
            return standDown(SERVICE_LOADER + ".service is not a private final Class field"
                    + " stored only by its constructors on this");
        }
        return new Setup(new ServiceLoaderModel(solver, helper, providers, sites, serviceVars), null);
    }

    private static Setup standDown(String reason) {
        return new Setup(null, reason);
    }

    /**
     * @return the result variable of the only call of {@code forName} in
     * {@code ir}, or {@code null} when there is none, more than one, or it
     * has no result
     */
    static @Nullable Var loadingResult(IR ir, String forName) {
        Var result = null;
        int calls = 0;
        for (Stmt stmt : ir) {
            if (stmt instanceof Invoke invoke && !invoke.isDynamic()
                    && invoke.getMethodRef().toString().equals(forName)) {
                calls++;
                result = invoke.getResult();
            }
        }
        return calls == 1 ? result : null;
    }

    /**
     * @return the variables stored into {@code ServiceLoader.service}, or an
     * empty set when the field is not a private final Class field, or a
     * method of ServiceLoader other than a constructor storing on
     * {@code this} writes it
     */
    private static Set<Var> serviceVars(ClassHierarchy hierarchy) {
        JClass loader = hierarchy.getJREClass(SERVICE_LOADER);
        if (loader == null) {
            return Set.of();
        }
        JField service = loader.getDeclaredField("service");
        if (service == null || !service.isPrivate() || !service.isFinal() || service.isStatic()
                || !service.getType().getName().equals(ClassNames.CLASS)) {
            return Set.of();
        }
        Set<Var> vars = Sets.newSet();
        for (JMethod method : loader.getDeclaredMethods()) {
            if (method.isAbstract() || method.isNative()) {
                continue;
            }
            IR ir = method.getIR();
            for (Stmt stmt : ir) {
                if (stmt instanceof StoreField store
                        && store.getFieldAccess().getFieldRef().resolveNullable() == service) {
                    if (!method.isConstructor()
                            || !(store.getFieldAccess() instanceof InstanceFieldAccess access)
                            || access.getBase() != ir.getThis()) {
                        return Set.of();
                    }
                    vars.add(identitySource(ir, store.getRValue()));
                }
            }
        }
        return vars;
    }

    /**
     * (lane s118 sl4, A) The variable whose Class objects stand for those
     * stored from {@code stored}: through copies and casts (each the only
     * definition of its variable) back to an identity call, a call whose
     * target resolves exactly (static or special) and returns its parameter
     * {@code i} at every return, never assigning it ({@link #identityParam});
     * then argument {@code i} of that call, and so on. Without such a call:
     * {@code stored} itself.
     * <p>
     * Soundness: at run time such a call returns its argument {@code i}
     * (or throws), a copy its source and a cast its operand (or throws), so
     * every value stored is a value of the argument in the same method
     * invocation, hence in the same context: the argument's points-to set
     * at that context holds it. The objects of the argument are those the
     * callers pass into this method, not the merged returns of a shared
     * helper such as a null check of every caller.
     */
    static Var identitySource(IR ir, Var stored) {
        Var source = stored;
        Var var = stored;
        for (int steps = 0; steps < ir.getStmts().size(); steps++) {
            Stmt def = onlyDefinition(ir, var);
            int param = def instanceof Invoke invoke ? identityParam(invoke) : -1;
            if (def instanceof Copy copy) {
                var = copy.getRValue();
            } else if (def instanceof Cast cast) {
                var = cast.getRValue().getValue();
            } else if (def instanceof Invoke invoke && param >= 0) {
                var = invoke.getInvokeExp().getArg(param);
                source = var;
            } else {
                break;
            }
        }
        return source;
    }

    /**
     * @return the only statement of {@code ir} that defines {@code var}, or
     * {@code null} when there is none (a parameter) or more than one
     */
    private static @Nullable Stmt onlyDefinition(IR ir, Var var) {
        Stmt only = null;
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(def -> def == var).isPresent()) {
                if (only != null) {
                    return null;
                }
                only = stmt;
            }
        }
        return only;
    }

    /**
     * @return {@code i} when {@code invoke} is a static or special call
     * whose target has a body, at least one return, and returns its
     * parameter {@code i} at every return, never assigning it; else -1
     */
    static int identityParam(Invoke invoke) {
        if (invoke.isDynamic() || !invoke.isStatic() && !invoke.isSpecial()) {
            return -1;
        }
        JMethod target = invoke.getMethodRef().resolveNullable();
        if (target == null || target.isAbstract() || target.isNative()) {
            return -1;
        }
        IR ir = target.getIR();
        int param = -1;
        for (Stmt stmt : ir) {
            if (stmt instanceof Return ret) {
                Var value = ret.getValue();
                int i = value == null ? -1 : ir.getParams().indexOf(value);
                if (i < 0 || param >= 0 && i != param) {
                    return -1;
                }
                param = i;
            }
        }
        if (param < 0) {
            return -1;
        }
        Var value = ir.getParam(param);
        for (Stmt stmt : ir) {
            if (stmt.getDef().filter(def -> def == value).isPresent()) {
                return -1;
            }
        }
        return param;
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (!serviceVars.contains(csVar.getVar())) {
            return;
        }
        see(all, csVar, pts);
        if (isOfPlace(csVar.getContext())) {
            see(placeOf(csVar.getContext()), csVar, pts);
        }
    }

    private boolean isOfPlace(Context context) {
        return selector != null && selector.isLoaderContext(context);
    }

    private Place placeOf(Context context) {
        return places.computeIfAbsent(context, Place::new);
    }

    /**
     * Adds the services {@code pts} to {@code place} and gives their
     * providers to its sites.
     */
    private void see(Place place, CSVar csVar, PointsToSet pts) {
        List<String> names = new ArrayList<>();
        for (CSObj obj : pts) {
            JClass bound = MetaObjHelper.boundOf(obj);
            if (bound != null) {
                // a Class object of bound or a subtype of it (lane s118 sl4, B)
                if (!place.unknownService && place.bounds.add(bound)) {
                    logger.info("service-loader-providers: a service bounded by {} at {}", bound, csVar);
                    names.addAll(providersBoundedBy(bound));
                }
            } else if (MergedArrayClasses.isMerged(obj.getObject())) {
                continue; // as an array below
            } else if (!(obj.getObject().getAllocation() instanceof ClassLiteral literal)) {
                // a Class object that names no class: any service
                if (!place.unknownService) {
                    place.unknownService = true;
                    logger.info("service-loader-providers: an unknown service at {}: {}", csVar, obj);
                    names.addAll(allProviders());
                }
            } else if (literal.getTypeValue() instanceof ClassType type
                    && place.services.add(type.getName())) {
                names.addAll(providersOf(type.getName()));
            }
            // an array or primitive Class: no provider is a subtype of it,
            // and no module can provide it, so ServiceLoader makes no object
        }
        Set<String> leftOut = Sets.newSet();
        List<JClass> added = new ArrayList<>();
        for (String name : names) {
            JClass provider = hierarchy.getClass(name);
            if (provider == null || provider.isPhantom()) {
                if (place.absent.add(name)) {
                    leftOut.add(name);
                }
            } else if (place.givenSet.add(provider)) {
                place.given.add(provider);
                added.add(provider);
            }
        }
        if (!leftOut.isEmpty() && isAsked(place)) {
            warnLeftOut(csVar, leftOut);
        }
        for (int i = 0; i < place.siteContexts.size(); i++) {
            give(place.siteContexts.get(i), place.siteResults.get(i), added);
        }
    }

    /**
     * @return whether the providers of {@code place} are loaded somewhere;
     * without {@link #selector}, always
     */
    private boolean isAsked(Place place) {
        return selector == null || !place.siteContexts.isEmpty();
    }

    private static void warnLeftOut(Object service, Set<String> names) {
        logger.warn("service-loader-providers: a service at {} can have {} providers that are not in"
                + " the world and get no object: {}", service, names.size(), names.stream().sorted().toList());
    }

    private List<String> providersOf(String service) {
        Set<String> only = testServices;
        return only == null || only.contains(service)
                ? providers.providersOf(service) : List.of();
    }

    /**
     * (lane s118 sl4, B) The providers of every service that a Class object
     * of {@code bound} or a subtype of it can name: one that
     * {@link #mayBeSubtype may be a subtype} of {@code bound}, for a service
     * that is not a class of the world by its class files
     * ({@link ServiceProviders#mayBeSubtype}; one that cannot be read may be).
     * <p>
     * Soundness: the bounded object stands only for classes C for which
     * {@code bound.isAssignableFrom(C)} returned true ({@link ForNameGuards}),
     * so a ServiceLoader made for it loads the providers registered under
     * the name of such a C; every registered service that can be such a C is
     * kept.
     */
    private List<String> providersBoundedBy(JClass bound) {
        Set<String> only = testServices;
        List<String> names = new ArrayList<>();
        for (String service : providers.services()) {
            if (only != null && !only.contains(service)) {
                continue;
            }
            JClass serviceClass = hierarchy.getClass(service);
            if (serviceClass == null ? providers.mayBeSubtype(service, bound.getName())
                    : mayBeSubtype(bound, serviceClass)) {
                names.addAll(providers.providersOf(service));
            }
        }
        return names;
    }

    /**
     * @return whether {@code jclass} is {@code bound} or a subtype of it in
     * the world, or has a phantom class among itself and its supertypes
     * (whose own supertypes are not known)
     */
    private boolean mayBeSubtype(JClass bound, JClass jclass) {
        if (hierarchy.isSubclass(bound, jclass)) {
            return true;
        }
        Set<JClass> seen = Sets.newSet();
        List<JClass> work = new ArrayList<>(List.of(jclass));
        while (!work.isEmpty()) {
            JClass c = work.remove(work.size() - 1);
            if (!seen.add(c)) {
                continue;
            }
            if (c.isPhantom()) {
                return true;
            }
            JClass superClass = c.getSuperClass();
            if (superClass != null) {
                work.add(superClass);
            }
            work.addAll(c.getInterfaces());
        }
        return false;
    }

    private List<String> allProviders() {
        Set<String> only = testServices;
        if (only == null) {
            return providers.allProviders();
        }
        return only.stream().sorted()
                .flatMap(service -> providers.providersOf(service).stream()).toList();
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        Var result = sites.get(csMethod.getMethod());
        if (result != null) {
            Place place = isOfPlace(csMethod.getContext()) ? placeOf(csMethod.getContext()) : all;
            if (!isAsked(place) && !place.absent.isEmpty()) {
                warnLeftOut(csMethod, place.absent);
            }
            place.siteContexts.add(csMethod.getContext());
            place.siteResults.add(result);
            give(csMethod.getContext(), result, place.given);
        }
    }

    private void give(Context context, Var result, List<JClass> classes) {
        for (JClass provider : classes) {
            solver.initializeClass(provider);
            solver.addVarPointsTo(context, result, helper.getMetaObj(provider));
        }
    }

    @Override
    public void onFinish() {
        Map<String, Set<String>> missing = missingByPlace();
        Set<String> absent = Sets.newSet();
        missing.values().forEach(absent::addAll);
        solver.getResult().storeResult(LEFT_OUT_KEY, Set.copyOf(absent));
        logger.info("service-loader-providers: {} services seen{}, {} bounded unknown ones {},"
                        + " {} provider classes given, {} named providers not in the world",
                all.services.size(), all.unknownService ? " and an unknown one" : "", all.bounds.size(),
                all.bounds.stream().map(JClass::getName).sorted().toList(), all.given.size(), absent.size());
        if (selector != null) {
            logPlaces();
        }
        String unseen = whyServicesCanBeUnseen();
        if (!absent.isEmpty()) {
            logger.warn("service-loader-providers: INCOMPLETE, providers of services seen are missing: {}",
                    selector == null ? absent.stream().sorted().toList() : missing);
        } else if (unseen != null) {
            logger.warn("service-loader-providers: NOT DECIDED, services can be unseen: {}", unseen);
        } else {
            logger.info("service-loader-providers: COMPLETE, the world has every provider of every service seen");
        }
    }

    /**
     * @return the names of the missing providers of each place that asks for
     * providers, by the place's name, sorted
     */
    private Map<String, Set<String>> missingByPlace() {
        Map<String, Set<String>> missing = new TreeMap<>();
        List<Place> asked = new ArrayList<>(places.values());
        asked.add(all);
        for (Place place : asked) {
            if (isAsked(place) && !place.absent.isEmpty()) {
                missing.computeIfAbsent(String.valueOf(place.context == null ? "any ServiceLoader" : place.context),
                        k -> new TreeSet<>()).addAll(place.absent);
            }
        }
        return missing;
    }

    private void logPlaces() {
        List<String> idle = places.values().stream()
                .filter(place -> !isAsked(place))
                .map(place -> String.valueOf(place.context)).sorted().toList();
        logger.info("service-loader-providers: {} places make ServiceLoader objects; {} of them load no provider: {};"
                        + " {} sites run for any ServiceLoader",
                places.size(), idle.size(), idle, all.siteContexts.size());
        places.values().stream().filter(this::isAsked).sorted(
                        (a, b) -> String.valueOf(a.context).compareTo(String.valueOf(b.context)))
                .forEach(place -> logger.info("service-loader-providers: {} services{} and {} bounded ones at {}",
                        place.services.size(), place.unknownService ? ", an unknown one" : "",
                        place.bounds.size(), place.context));
    }

    /**
     * @return why this run can miss a service that reaches a ServiceLoader
     * in the analysed code, or {@code null}
     */
    private @Nullable String whyServicesCanBeUnseen() {
        if (solver.isStoppedByTimeLimit()) {
            return "the analysis stopped at its time limit";
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            return "reflection-inference is not string-constant";
        }
        if (solver.getOptions().getBoolean("only-app")) {
            return "only-app is on";
        }
        return solver.getOptions().getString("reflection-log") != null ? "a reflection log is read" : null;
    }
}
