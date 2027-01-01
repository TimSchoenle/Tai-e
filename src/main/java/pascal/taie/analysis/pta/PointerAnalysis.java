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

package pascal.taie.analysis.pta;

import org.jspecify.annotations.Nullable;
import org.slf4j.event.Level;
import pascal.taie.World;
import pascal.taie.analysis.ProgramAnalysis;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.MapBasedCSManager;
import pascal.taie.analysis.pta.core.cs.selector.ApplicationMethods;
import pascal.taie.analysis.pta.core.cs.selector.CollectSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContainerPlaces;
import pascal.taie.analysis.pta.core.cs.selector.ContainerReceiverSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelector;
import pascal.taie.analysis.pta.core.cs.selector.ContextSelectorFactory;
import pascal.taie.analysis.pta.core.cs.selector.FunctionSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.MakerSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.MapComputeSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.MethodUtilSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.OwnerSelector;
import pascal.taie.analysis.pta.core.cs.selector.PrivilegedSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.SelectorOptions;
import pascal.taie.analysis.pta.core.cs.selector.ServiceLoaderSiteSelector;
import pascal.taie.analysis.pta.core.cs.selector.SplittingSelector;
import pascal.taie.analysis.pta.core.cs.selector.ThrowableReceiverSelector;
import pascal.taie.analysis.pta.core.heap.AllocationSiteBasedModel;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.solver.ArrayReturnTypes;
import pascal.taie.analysis.pta.core.solver.CloneChecks;
import pascal.taie.analysis.pta.core.solver.DefaultSolver;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.gson.GsonKeptTypes;
import pascal.taie.analysis.pta.plugin.AnalysisTimer;
import pascal.taie.analysis.pta.plugin.ClassInitializer;
import pascal.taie.analysis.pta.plugin.CompositePlugin;
import pascal.taie.analysis.pta.plugin.EntryPointHandler;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.ReferenceHandler;
import pascal.taie.analysis.pta.plugin.ResultProcessor;
import pascal.taie.analysis.pta.plugin.ThreadHandler;
import pascal.taie.analysis.pta.plugin.android.AndroidAnalysis;
import pascal.taie.analysis.pta.plugin.exception.ClassStartPlaces;
import pascal.taie.analysis.pta.plugin.exception.ExceptionAnalysis;
import pascal.taie.analysis.pta.plugin.invokedynamic.InvokeDynamicAnalysis;
import pascal.taie.analysis.pta.plugin.invokedynamic.Java9StringConcatHandler;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaAnalysis;
import pascal.taie.analysis.pta.plugin.natives.NativeModeller;
import pascal.taie.analysis.pta.plugin.reflection.ReflectionAnalysis;
import pascal.taie.analysis.pta.plugin.reflection.ReflectiveActionModel;
import pascal.taie.analysis.pta.plugin.spring.SpringAnalysis;
import pascal.taie.analysis.pta.plugin.taint.TaintAnalysis;
import pascal.taie.analysis.pta.toolkit.CollectionMethods;
import pascal.taie.analysis.pta.toolkit.mahjong.Mahjong;
import pascal.taie.analysis.pta.toolkit.scaler.Scaler;
import pascal.taie.analysis.pta.toolkit.zipper.Zipper;
import pascal.taie.config.AnalysisConfig;
import pascal.taie.config.AnalysisOptions;
import pascal.taie.config.ConfigException;
import pascal.taie.frontend.java.closedworld.ServiceElementLoads;
import pascal.taie.frontend.java.closedworld.ServiceProviders;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.Monitor;
import pascal.taie.util.collection.Maps;

import java.lang.reflect.Constructor;
import java.lang.reflect.InvocationTargetException;
import java.util.List;
import java.util.Map;
import java.util.function.Predicate;

public class PointerAnalysis extends ProgramAnalysis<PointerAnalysisResult> {

    public static final String ID = "pta";

    public PointerAnalysis(AnalysisConfig config) {
        super(config);
    }

    @Override
    @SuppressWarnings("unchecked")
    public PointerAnalysisResult analyze() {
        AnalysisOptions options = getOptions();
        HeapModel heapModel = new AllocationSiteBasedModel(options);
        ContextSelector selector = null;
        String advanced = options.getString("advanced");
        String cs = options.getString("cs");
        // noinspection unchecked
        SelectorOptions selectorOptions = new SelectorOptions(
                (List<String>) options.get(SelectorOptions.OPTION));
        if (advanced != null) {
            if (advanced.equals("collection")) {
                selector = ContextSelectorFactory.makeSelectiveSelector(cs,
                        new CollectionMethods(World.get().getClassHierarchy()).get(),
                        selectorOptions);
            } else {
                // run context-insensitive analysis as pre-analysis
                PointerAnalysisResult preResult = runAnalysis(heapModel,
                        ContextSelectorFactory.makeCISelector(), () -> { });
                if (advanced.startsWith("scaler")) {
                    selector = Monitor.runAndCount(() -> ContextSelectorFactory
                                    .makeGuidedSelector(Scaler.run(preResult, advanced)),
                            "Scaler", Level.INFO);
                } else if (advanced.startsWith("zipper")) {
                    selector = Monitor.runAndCount(() -> ContextSelectorFactory
                                    .makeSelectiveSelector(cs, Zipper.run(preResult, advanced),
                                            selectorOptions),
                            "Zipper", Level.INFO);
                } else if (advanced.equals("mahjong")) {
                    heapModel = Monitor.runAndCount(() -> Mahjong.run(preResult, options),
                            "Mahjong", Level.INFO);
                } else {
                    throw new IllegalArgumentException(
                            "Illegal advanced analysis argument: " + advanced);
                }
            }
        }
        if (selector == null) {
            selector = ContextSelectorFactory.makePlainSelector(cs, selectorOptions);
        }
        selectorOptions.requireRead(advanced == null ? cs : cs + " with " + advanced);
        ApplicationMethods application = new ApplicationMethods(
                World.get().getOptions().getAppClassPath(), World.get().getOptions().getClassPath());
        List<String> madeTypes = (List<String>) options.get(MakerSiteSelector.OPTION);
        MakerSiteSelector makerSites = madeTypes.isEmpty() ? null
                : new MakerSiteSelector(selector, World.get().getClassHierarchy(), madeTypes, application);
        if (makerSites != null) {
            // inside the next one, which reads the heap contexts of the containers
            selector = makerSites;
        }
        List<String> containerOwners = (List<String>) options.get("container-receiver-classes");
        ContainerPlaces sharedContainers = readPlaces(ContainerPlaces.SHARED, containerOwners);
        ContainerPlaces ownerContainers = readPlaces(ContainerPlaces.OWNERS, containerOwners);
        Runnable afterStart = () -> { };
        if (options.getBoolean("container-receiver-contexts")) {
            ContainerReceiverSelector containers = new ContainerReceiverSelector(selector,
                    World.get().getClassHierarchy(), containerOwners, application,
                    sharedContainers, ownerContainers,
                    options.getBoolean(ContainerReceiverSelector.IMMUTABLE_OPTION));
            selector = containers;
            afterStart = containers::requirePlaces;
        } else if (!containerOwners.isEmpty()) {
            throw new ConfigException(
                    "container-receiver-classes needs container-receiver-contexts");
        } else if (options.getBoolean(ContainerReceiverSelector.IMMUTABLE_OPTION)) {
            throw new ConfigException(ContainerReceiverSelector.IMMUTABLE_OPTION
                    + " needs container-receiver-contexts");
        }
        if (options.getBoolean("map-compute-site-contexts")) {
            selector = new MapComputeSiteSelector(selector);
        }
        Predicate<Context> callerContexts = context -> false;
        if (options.getBoolean("method-util-site-contexts")) {
            callerContexts = MethodUtilSiteSelector::isCallerContext;
            selector = new MethodUtilSiteSelector(selector);
        }
        Map<String, SplittingSelector> splits = Maps.newLinkedHashMap();
        selector = addSplits(selector, options, splits, application);
        if (options.getBoolean(ServiceProviders.SITE_CONTEXTS_OPTION)) {
            if (options.getString("advanced") != null) {
                throw new ConfigException(ServiceProviders.SITE_CONTEXTS_OPTION
                        + " does not work with an advanced analysis");
            }
            // the outermost one but for PrivilegedSiteSelector:
            // ServiceLoaderModel asks it for its contexts;
            // in a world without ServiceLoader that model stands down
            if (World.get().getClassHierarchy().getJREClass(ServiceLoaderSiteSelector.LOADER) != null) {
                selector = new ServiceLoaderSiteSelector(selector, World.get().getClassHierarchy(),
                        ReflectiveActionModel::isReflectiveObj,
                        World.get().<List<String>>getResult(ServiceElementLoads.RESULT_KEY, List.of()),
                        callerContexts);
            }
        }
        if (options.getBoolean(PrivilegedSiteSelector.OPTION)) {
            if (options.getBoolean("only-app")) {
                throw new ConfigException(PrivilegedSiteSelector.OPTION
                        + " needs only-app:false, the bodies are those of the JDK");
            }
            if (options.getString("advanced") != null) {
                throw new ConfigException(PrivilegedSiteSelector.OPTION
                        + " does not work with an advanced analysis");
            }
            selector = new PrivilegedSiteSelector(selector, World.get().getClassHierarchy());
        }
        PointerAnalysisResult result = runAnalysis(heapModel, selector, afterStart);
        selectorOptions.requireTested(cs);
        splits.forEach((option, split) -> split.requireEffect(option));
        if (makerSites != null) {
            makerSites.requireApplied();
        }
        if (sharedContainers != null) {
            sharedContainers.report();
        }
        if (ownerContainers != null) {
            ownerContainers.report();
        }
        application.report();
        return result;
    }

    /**
     * @return the containers of the list that the option names, {@code null}
     * if it names none
     */
    private @Nullable ContainerPlaces readPlaces(String option, List<String> containerOwners) {
        String file = getOptions().getString(option);
        if (file == null) {
            return null;
        }
        if (containerOwners.isEmpty()) {
            throw new ConfigException(option + " needs container-receiver-classes");
        }
        return ContainerPlaces.read(option, file);
    }

    /**
     * Wraps the selector for each option that splits further calls, and
     * records the wrappers by option. The last one is asked first.
     */
    private static ContextSelector addSplits(ContextSelector selector, AnalysisOptions options,
                                             Map<String, SplittingSelector> splits,
                                             ApplicationMethods application) {
        String functions = options.getString("function-site-contexts");
        if (functions != null) {
            selector = record(splits, "function-site-contexts",
                    new FunctionSiteSelector(selector, functions,
                            application.requiredBy("function-site-contexts"),
                            functionLambdas(options),
                            options.getString("function-site-callers")));
        } else if (!"site".equals(options.getString("function-site-lambdas"))
                || !"all".equals(options.getString("function-site-callers"))) {
            throw new ConfigException("function-site-lambdas and function-site-callers"
                    + " need function-site-contexts");
        }
        List<String> owners = names(options, "owner-classes");
        List<String> receivers = names(options, "receiver-classes");
        List<String> containers = names(options, "owner-containers");
        List<String> factories = names(options, "owner-factories");
        if (!(owners.isEmpty() && receivers.isEmpty()
                && containers.isEmpty() && factories.isEmpty())) {
            selector = record(splits, "owner contexts",
                    new OwnerSelector(selector, owners, receivers, containers, factories,
                            application.requiredBy("owner-classes and receiver-classes")));
        }
        if (options.getBoolean(CollectSiteSelector.OPTION)) {
            selector = record(splits, CollectSiteSelector.OPTION, new CollectSiteSelector(selector,
                    application.requiredBy(CollectSiteSelector.OPTION)));
        }
        if (options.getBoolean("throwable-receiver-contexts")) {
            selector = record(splits, "throwable-receiver-contexts",
                    new ThrowableReceiverSelector(selector));
        }
        return selector;
    }

    private static FunctionSiteSelector.Lambdas functionLambdas(AnalysisOptions options) {
        FunctionSiteSelector.Lambdas lambdas =
                FunctionSiteSelector.Lambdas.of(options.getString("function-site-lambdas"));
        if (lambdas != FunctionSiteSelector.Lambdas.SITE
                && !"all-static".equals(String.valueOf(options.get("lambda-creation-contexts")))) {
            throw new ConfigException("function-site-lambdas needs"
                    + " lambda-creation-contexts:all-static");
        }
        return lambdas;
    }

    @SuppressWarnings("unchecked")
    private static List<String> names(AnalysisOptions options, String option) {
        return (List<String>) options.get(option);
    }

    private static ContextSelector record(Map<String, SplittingSelector> splits, String option,
                                          SplittingSelector split) {
        splits.put(option, split);
        return split;
    }

    /**
     * @param afterStart runs when all plugins have started, before the first
     *                   method is analysed
     */
    private PointerAnalysisResult runAnalysis(HeapModel heapModel, ContextSelector selector,
                                              Runnable afterStart) {
        AnalysisOptions options = getOptions();
        DefaultSolver solver = new DefaultSolver(options,
                heapModel, selector, new MapBasedCSManager());
        // The initialization of some Plugins may read the fields in solver,
        // e.g., contextSelector or csManager, thus we initialize Plugins
        // after setting all other fields of solver.
        ReflectionAnalysis reflection = setPlugin(solver, options, afterStart);
        solver.solve();
        if (reflection != null) {
            reflection.requireEffect();
        }
        return solver.getResult();
    }

    /**
     * @return the reflection analysis, null if the options ask for none
     */
    private static @Nullable ReflectionAnalysis setPlugin(DefaultSolver solver,
                                                          AnalysisOptions options,
                                                          Runnable afterStart) {
        CompositePlugin plugin = new CompositePlugin();
        ExceptionAnalysis exceptions = new ExceptionAnalysis();
        // add builtin plugins
        // To record elapsed time precisely, AnalysisTimer should be added at first.
        plugin.addPlugin(
                new AnalysisTimer(),
                new EntryPointHandler(),
                new ClassInitializer(),
                new ThreadHandler(),
                new NativeModeller(),
                exceptions
        );
        ArrayReturnTypes arrayReturns = ArrayReturnTypes.install(solver);
        if (arrayReturns != null) {
            plugin.addPlugin(arrayReturns);
        }
        CloneChecks cloneChecks = CloneChecks.install(solver, exceptions);
        if (cloneChecks != null) {
            plugin.addPlugin(cloneChecks);
        }
        if (options.getBoolean("class-start-exceptions")) {
            if (options.getInt("reflection-members-lazy") >= 0) {
                throw new ConfigException("class-start-exceptions does not work with"
                        + " reflection-members-lazy: a placeholder does not name the classes it stands for");
            }
            plugin.addPlugin(new ClassStartPlaces(solver, exceptions));
        }
        if (World.get().getOptions().isAndroidMode()) {
            plugin.addPlugin(new AndroidAnalysis());
        }
        int javaVersion = World.get().getOptions().getJavaVersion();
        // current reference handler doesn't support Java 9-24
        if (javaVersion < 9 || javaVersion >= 25) {
            plugin.addPlugin(new ReferenceHandler());
        }
        if (javaVersion >= 8) {
            plugin.addPlugin(new LambdaAnalysis());
        }
        if (javaVersion >= 9) {
            plugin.addPlugin(new Java9StringConcatHandler());
        }
        ReflectionAnalysis reflection = null;
        if (options.getString("reflection-inference") != null ||
                options.getString("reflection-log") != null) {
            reflection = new ReflectionAnalysis();
            plugin.addPlugin(reflection);
        }
        if (options.getBoolean(GsonKeptTypes.OPTION)) {
            if (!options.getBoolean("gson-read-closure")) {
                throw new ConfigException(GsonKeptTypes.OPTION + " needs gson-read-closure");
            }
            plugin.addPlugin(new GsonKeptTypes());
        }
        if (options.getBoolean("handle-invokedynamic") &&
                InvokeDynamicAnalysis.useMethodHandle()) {
            plugin.addPlugin(new InvokeDynamicAnalysis());
        }
        if (options.getString("taint-config") != null
                || !((List<String>) options.get("taint-config-providers")).isEmpty()) {
            plugin.addPlugin(new TaintAnalysis());
        }
        if (options.getBoolean("spring")) {
            plugin.addPlugin(new SpringAnalysis());
        }
        plugin.addPlugin(new ResultProcessor());
        // add plugins specified in options
        // noinspection unchecked
        addPlugins(plugin, (List<String>) options.get("plugins"));
        if (arrayReturns != null) {
            plugin.addPlugin(arrayReturns.lastPlugin());
        }
        // the last one to start
        plugin.addPlugin(new Plugin() {
            @Override
            public void onStart() {
                afterStart.run();
            }
        });
        // connects plugins and solver
        plugin.setSolver(solver);
        solver.setPlugin(plugin);
        return reflection;
    }

    private static void addPlugins(CompositePlugin plugin,
                                   List<String> pluginClasses) {
        for (String pluginClass : pluginClasses) {
            try {
                Class<?> clazz = Class.forName(pluginClass);
                Constructor<?> ctor = clazz.getConstructor();
                Plugin newPlugin = (Plugin) ctor.newInstance();
                plugin.addPlugin(newPlugin);
            } catch (ClassNotFoundException e) {
                throw new ConfigException(
                        "Plugin class " + pluginClass + " is not found");
            } catch (IllegalAccessException | NoSuchMethodException e) {
                throw new AnalysisException("Failed to get constructor of " +
                        pluginClass + ", does the plugin class" +
                        " provide a public non-arg constructor?");
            } catch (InvocationTargetException | InstantiationException e) {
                throw new AnalysisException(
                        "Failed to create plugin instance for " + pluginClass, e);
            }
        }
    }
}
