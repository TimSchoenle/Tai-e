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

package pascal.taie.analysis.pta.core.solver;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.WorldBuilder;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.JdkImage;
import pascal.taie.frontend.java.JavaWorldBuilder;
import pascal.taie.frontend.java.closedworld.ModuleUses;
import pascal.taie.analysis.pta.core.heap.MergedArrayClasses;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.AssignLiteral;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.Supplier;

/**
 * Option {@code service-loader-caller-uses}: the services a named module of
 * the JDK can load.
 * <p>
 * {@code ServiceLoader.load(Class)}, {@code load(Class, ClassLoader)} and
 * {@code loadInstalled(Class)} hand their caller's class
 * ({@code Reflection.getCallerClass}) and their first argument to a
 * constructor of {@code ServiceLoader}, which throws unless
 * {@code Module.canUse} holds for the caller's module and the service: the
 * module is unnamed or automatic, its descriptor declares {@code uses} of a
 * class of that name, or {@code Module.implAddUses}, the only writer of the
 * added uses, got the class. So at a call in a method of such a module only
 * these Class objects get past the call. A Class object of an unknown class
 * stands for any of them and becomes the Class objects of the declared
 * services, by their names also where the world lacks the class. What
 * a call of {@code Module.addUses} or of its JDK-internal forms passes flows
 * into every such call, whatever module it was for. The
 * services are not known when a {@code Method.invoke} may call such a method,
 * when code calls {@code Instrumentation.redefineModule}, and when code has
 * the name of such a method as a string constant (as a lookup of a method
 * handle needs, whose calls the analysis does not model): from then on every
 * call passes every class. Not seen is a handle that code looks up by a name
 * it computes, or makes of an enumerated {@code Method}.
 * <p>
 * Premises, those of the options {@code reflection-jdk-by-module} and
 * {@code reflection-tested-constructors}: the program runs on the unpatched
 * modules of the analysed JDK, and no code of the client or its libraries
 * overwrites the private fields of the classes of java.base (here the module
 * of a class, its descriptor and the added uses).
 * <p>
 * Left as they are: the calls of {@code java.base}, whose uses are not
 * checked before the VM has booted, of a class the world read from the class
 * path ({@code JClass#isApplication}), of a reflective or method reference
 * caller (no such call is a call statement of {@code load}), and
 * {@code load(ModuleLayer, Class)}.
 * <p>
 * The modules are those of the JDK image the world reads
 * ({@link ModuleUses}). Stands down, with one log line, unless
 * the world is built by the Java frontend (whose application flag means the
 * class-path origin) and reads that JDK.
 */
final class ServiceUses {

    private static final Logger logger = LoggerFactory.getLogger(ServiceUses.class);

    /** The option that turns the rule on. */
    static final String OPTION = ModuleUses.OPTION;

    private static final String SERVICE_LOADER = "java.util.ServiceLoader";

    /** Every way of the JDK to add a service: the class, then the method; the service is the last argument. */
    private static final Map<String, Set<String>> ADD_USES = Map.of(
            "java.lang.Module", Set.of("java.lang.Module addUses(java.lang.Class)",
                    "void implAddUses(java.lang.Class)"),
            "jdk.internal.module.Modules", Set.of("void addUses(java.lang.Module,java.lang.Class)"),
            "jdk.internal.access.JavaLangAccess", Set.of("void addUses(java.lang.Module,java.lang.Class)"));

    /** {@code java.lang.instrument.Instrumentation}'s way to add services, a set of them. */
    private static final String REDEFINE_MODULE = "redefineModule";

    private static final Set<String> INSTRUMENTATION = Set.of(
            "java.lang.instrument.Instrumentation", "sun.instrument.InstrumentationImpl");

    private static final Set<String> NAMES = Set.of("addUses", "implAddUses", REDEFINE_MODULE);

    /** The only writer of the services added to a module. */
    private static final String WRITER = "<java.lang.Module: void implAddUses(java.lang.Class)>";

    private static final int SHOWN = 100;

    /** The checked loaders that take the service as their argument 0. */
    private static final Set<String> LOADS = Set.of(
            "java.util.ServiceLoader load(java.lang.Class)",
            "java.util.ServiceLoader load(java.lang.Class,java.lang.ClassLoader)",
            "java.util.ServiceLoader loadInstalled(java.lang.Class)");

    private final ModuleUses moduleUses;

    private final TypeSystem typeSystem;

    private final Function<ClassLiteral, CSObj> classObjects;

    private final Supplier<PointsToSet> ptsFactory;

    /** One filter for each set of declared services. */
    private final Map<Set<String>, Filter> filters = Maps.newMap();

    /** Whether services no one knows may have been added: no call has a filter any more. */
    private boolean open;

    private ServiceUses(ModuleUses moduleUses, TypeSystem typeSystem,
                        Function<ClassLiteral, CSObj> classObjects, Supplier<PointsToSet> ptsFactory) {
        this.moduleUses = moduleUses;
        this.typeSystem = typeSystem;
        this.classObjects = classObjects;
        this.ptsFactory = ptsFactory;
    }

    /**
     * @param builder      the class of the builder of the world
     * @param readsImage   whether the world reads a JDK image
     * @param classObjects gives the object of a class literal
     * @param ptsFactory   gives an empty points-to set
     * @return the rule, or {@code null} (logged) when it stands down
     */
    static @Nullable ServiceUses of(@Nullable Class<? extends WorldBuilder> builder, boolean readsImage,
                                    ClassHierarchy hierarchy, TypeSystem typeSystem,
                                    Function<ClassLiteral, CSObj> classObjects, Supplier<PointsToSet> ptsFactory) {
        if (builder != JavaWorldBuilder.class) {
            logger.info("{}: stands down, the world builder is {}", OPTION,
                    builder == null ? null : builder.getName());
            return null;
        }
        if (!readsImage) {
            logger.info("{}: stands down, the world reads no JDK image", OPTION);
            return null;
        }
        if (hierarchy.getMethod(WRITER) == null) {
            logger.info("{}: stands down, {} is missing", OPTION, WRITER);
            return null;
        }
        ModuleUses moduleUses = ModuleUses.of(JdkImage.ofWorld().moduleDescriptors());
        logger.info("{}: on, {} packages of bounded modules", OPTION, moduleUses.packageCount());
        return new ServiceUses(moduleUses, typeSystem, classObjects, ptsFactory);
    }

    /**
     * @return whether the last parameter of {@code method}, a method with a
     * body, gets the services added to a module at run time
     */
    static boolean addsUses(JMethod method) {
        return !method.isAbstract()
                && addsUses(method.getDeclaringClass().getName(), method.getSubsignature().toString());
    }

    /**
     * @return whether the last argument of the call is a service added to a
     * module at run time; asked of the call, as the analysis knows no module
     * for a {@code Class.getModule()}, whose field the VM sets
     */
    static boolean addsUses(Invoke invoke) {
        return !invoke.isDynamic()
                && addsUses(invoke.getMethodRef().getDeclaringClass().getName(),
                invoke.getMethodRef().getSubsignature().toString());
    }

    /**
     * @param caller the class whose {@code Method.invoke} calls
     *               {@code target}
     * @return whether the call may add a service to a module with a filter.
     * {@code Module.addUses} adds only to the module of its caller
     * ({@code Reflection.getCallerClass}), of {@code Method.invoke} the class
     * that calls it
     */
    boolean mayAddUses(JMethod target, JClass caller) {
        if (!NAMES.contains(target.getName())) {
            return false;
        }
        String clazz = target.getDeclaringClass().getName();
        if (INSTRUMENTATION.contains(clazz)) {
            return true;
        }
        String subsignature = target.getSubsignature().toString();
        if (ADD_USES.values().stream().noneMatch(methods -> methods.contains(subsignature))) {
            return false;
        }
        return !target.isPublic() || !clazz.equals("java.lang.Module") || usesOf(caller) != null;
    }

    /**
     * @return whether the statement adds a set of services to a module, or
     * names a method that adds services
     */
    static boolean mayAddUses(Stmt stmt) {
        if (stmt instanceof AssignLiteral assign) {
            return assign.getRValue() instanceof StringLiteral name && NAMES.contains(name.getString());
        }
        return stmt instanceof Invoke invoke && !invoke.isDynamic()
                && INSTRUMENTATION.contains(invoke.getMethodRef().getDeclaringClass().getName())
                && invoke.getMethodRef().getName().equals(REDEFINE_MODULE);
    }

    /**
     * Ends the filters.
     *
     * @return whether they had not ended before
     */
    boolean open(Object cause) {
        if (open) {
            return false;
        }
        open = true;
        logger.info("{}: every call passes every class from here on, services may be added by {}", OPTION, cause);
        return true;
    }

    /**
     * @return the services the module of {@code caller} uses, or
     * {@code null} if its calls have no filter
     */
    private @Nullable Set<String> usesOf(JClass caller) {
        return caller.isApplication() ? null : moduleUses.usesOf(caller.getName());
    }

    private static boolean addsUses(String clazz, String subsignature) {
        Set<String> methods = ADD_USES.get(clazz);
        return methods != null && methods.contains(subsignature);
    }

    /** Logs what the filters have refused and replaced. */
    void logRefused() {
        filters.forEach((uses, filter) -> logger.info("{}: the calls of the modules that use {} did not pass {} classes"
                        + " they do not use, but for uses added at run time ({} at most shown: {}){}", OPTION, uses.stream().sorted().toList(), filter.refused.size(),
                SHOWN, filter.refused.stream().sorted().limit(SHOWN).toList(),
                filter.unknown ? " and took an unknown class for the services they use" : ""));
    }

    /**
     * @return the filter of argument {@code index} of the call, or
     * {@code null} if it has none
     */
    @Nullable Transfer filterOf(Invoke invoke, int index) {
        if (open || index != 0 || invoke.isDynamic()) {
            return null;
        }
        MethodRef ref = invoke.getMethodRef();
        if (!ref.getDeclaringClass().getName().equals(SERVICE_LOADER)
                || !LOADS.contains(ref.getSubsignature().toString())) {
            return null;
        }
        Set<String> uses = usesOf(invoke.getContainer().getDeclaringClass());
        return uses == null ? null : filters.computeIfAbsent(uses, this::newFilter);
    }

    private Filter newFilter(Set<String> uses) {
        return new Filter(uses, uses.stream().sorted()
                .map(service -> classObjects.apply(ClassLiteral.get(typeSystem.getClassType(service))))
                .toList());
    }

    /**
     * Passes the Class objects of the declared services, and what is no
     * Class object of a known class.
     */
    private final class Filter implements Transfer {

        private final Set<String> uses;

        /** What an unknown class stands for. */
        private final List<CSObj> declared;

        private final Set<String> refused = Sets.newConcurrentSet();

        private volatile boolean unknown;

        private Filter(Set<String> uses, List<CSObj> declared) {
            this.uses = uses;
            this.declared = declared;
        }

        @Override
        public PointsToSet apply(PointerFlowEdge edge, PointsToSet input) {
            PointsToSet result = ptsFactory.get();
            boolean anyService = false;
            for (CSObj o : input) {
                if (o.getObject().getAllocation() instanceof ClassLiteral literal) {
                    if (uses.contains(literal.getTypeValue().getName())) {
                        result.addObject(o);
                    } else {
                        refused.add(literal.getTypeValue().getName());
                    }
                } else if (MergedArrayClasses.isMerged(o.getObject())) {
                    refused.add("classes of arrays"); // an array is no service
                } else if (o.getObject().getType().getName().equals(ClassNames.CLASS)) {
                    anyService = true;
                } else {
                    result.addObject(o);
                }
            }
            if (anyService) {
                unknown = true;
                declared.forEach(result::addObject);
            }
            return result;
        }
    }
}
