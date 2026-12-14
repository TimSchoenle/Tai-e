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
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-rmi-dispatch-interface-methods}: two
 * {@code Method.invoke} calls of the JDK whose Method objects come out of a
 * map that only the JDK's own code fills get a target only from a Method
 * object that denotes a public method declared by an interface (the test is
 * on the denoted method, before dispatch on the receiver):
 * <ul>
 *     <li>{@code sun.rmi.server.UnicastServerRef#dispatch} (line 351 of JDK
 *     25 {@code UnicastServerRef.java}, {@code method.invoke(obj, params)}),
 *     whose Method comes from {@code hashToMethod_Map.get(op)}: owner premise
 *     S120-P15 says that map holds only what
 *     {@code UnicastServerRef$HashToMethod_Maps.computeValue} put there,
 *     results of {@code Class.getMethods()} on interfaces that extend
 *     {@code java.rmi.Remote};</li>
 *     <li>{@code sun.management.ManagementFactoryHelper$LoggingMXBeanAccess#invoke}
 *     (line 263, {@code m.invoke(impl, args)}), whose Method comes from
 *     {@code methods.get(methodName)}: owner premise S120-P16 says that map
 *     holds only what {@code initMethodMap} put there, results of
 *     {@code LoggingMXBean.getMethods()}; here the declaring interface must
 *     also be {@code java.util.logging.LoggingMXBean} or one of its
 *     superinterfaces. Option {@code reflection-logging-access} (owner
 *     premise P37) holds back the other targets of the same call and gives
 *     them back where no receiver implements the interface; this rule drops
 *     them for good, also those given back (they pass the same check). The
 *     two may be on together.</li>
 * </ul>
 * {@code Class.getMethods()} of an interface returns only public methods,
 * each declared by that interface or one of its superinterfaces (the methods
 * of {@code Object} are left out; for the analysis a redeclared
 * {@code equals}, {@code hashCode} or {@code toString} is kept as the method
 * of {@code Object}, see {@link Guarded}). The analysis merges the values of every
 * {@code HashMap}, so without the option these calls meet every Method object
 * the program puts into a map, among them
 * {@code AccessibleObject.setAccessible(AccessibleObject[], boolean)}, which
 * from a JDK caller opens every member.
 * <p>
 * Each site stands down on its own, with one log line naming the reason,
 * unless the world reads the JDK the analysis runs on, the class files the
 * premise speaks of have the SHA-256 pins of JDK 25.0.5 or of JDK 17.0.21
 * (all of one build; the same code), the map field is
 * an instance field of type {@code Map} that is neither public nor protected
 * and that only its own class writes (the JVM lets only the classes of its
 * package access it; their code is scanned), the method has one
 * {@code Method.invoke}, whose receiver is defined only by what
 * {@code Map.get} on a load of that field of {@code this} returns (directly
 * or through one cast), and, for the second site, the interface is a class
 * of the world.
 */
final class DispatchInterfaceMethods {

    private static final Logger logger = LoggerFactory.getLogger(DispatchInterfaceMethods.class);

    static final String OPTION = "reflection-rmi-dispatch-interface-methods";

    private static final String MAP = "java.util.Map";

    /**
     * One guarded call: where it is, the map field its Method objects come
     * from, the interface whose methods it gets ({@code null}: any interface)
     * and the SHA-256 pins of the class files the premise speaks of.
     *
     * @param module the module of the classes of {@code builds}
     * @param owner  the class that declares {@code method} and {@code field}
     * @param builds per pinned JDK build, class name to the SHA-256 hex digest
     *               of its class file; every map names the same classes
     */
    record Spec(String module, String owner, String method, String field,
                @Nullable String bound, List<Map<String, String>> builds) {

        Spec {
            if (builds.isEmpty()) {
                throw new IllegalArgumentException("no pinned build for " + owner);
            }
            for (Map<String, String> build : builds) {
                if (!build.keySet().equals(builds.get(0).keySet())) {
                    throw new IllegalArgumentException("pinned builds of " + owner + " name other classes");
                }
            }
        }

        String site() {
            return owner + "#" + method;
        }
    }

    /** {@code UnicastServerRef#dispatch} (S120-P15): JDK 25.0.5, JDK 17.0.21. */
    static final Spec RMI = new Spec("java.rmi", "sun.rmi.server.UnicastServerRef",
            "void dispatch(java.rmi.Remote,java.rmi.server.RemoteCall)", "hashToMethod_Map", null,
            List.of(Map.of("sun.rmi.server.UnicastServerRef",
                            "e2ff2638a732b7d822f0b758f9afbaf4fac1dbbf8c5639e5d2e9a1d9f254fec1",
                            "sun.rmi.server.UnicastServerRef$HashToMethod_Maps",
                            "69db470787cc71fc3475cfb1dccbc9600167a5c334e00a55919e9d800ab46d82",
                            "sun.rmi.server.UnicastServerRef2",
                            "a9d3fc2444aca8ba51b1db0695bbf3a4c7dc3aec03b769c4a8c2cc020eb2dd39",
                            "sun.rmi.server.WeakClassHashMap",
                            "7470d685b892d35a80ca44daf053c90647a49933b3527e3c8da415ed2580147b",
                            "sun.rmi.server.WeakClassHashMap$ValueCell",
                            "70b8ede5ec81c65457fbba63cce4f3107f822776cafc0017f368d3e840cb08c0"),
                    Map.of("sun.rmi.server.UnicastServerRef",
                            "23c9930a5cb9565cdb790a9220737bf8bd4e01cec9f45dc9d1df39c5ab51182a",
                            "sun.rmi.server.UnicastServerRef$HashToMethod_Maps",
                            "838638682a5f442595c8a515e5803743927105360343b5e580a720fb7ee3636a",
                            "sun.rmi.server.UnicastServerRef2",
                            "ce832dc3b1081483a8f9daf5ce498b31247a5f4246685c615a28fd8b3c0f3dcf",
                            "sun.rmi.server.WeakClassHashMap",
                            "5de88293ae49a74d72223a03031272139e148a85fd3ffdbe109acb2ac84ee953",
                            "sun.rmi.server.WeakClassHashMap$ValueCell",
                            "7a509f3c524ad56b975f04adee39898347fb71947507574fc4edd2d0566961ed")));

    /**
     * {@code ManagementFactoryHelper$LoggingMXBeanAccess#invoke} (S120-P16):
     * JDK 25.0.5, JDK 17.0.21.
     */
    static final Spec LOGGING = new Spec("java.management",
            "sun.management.ManagementFactoryHelper$LoggingMXBeanAccess",
            "java.lang.Object invoke(java.lang.String,java.lang.Object[])", "methods",
            "java.util.logging.LoggingMXBean",
            List.of(Map.of("sun.management.ManagementFactoryHelper$LoggingMXBeanAccess",
                            "c6c76b30a9da88c2e4baeb06af725154ce7ea6c0b85181128c9d25cc9031f68c"),
                    Map.of("sun.management.ManagementFactoryHelper$LoggingMXBeanAccess",
                            "6055e8ca2c30d80038d98595541017be96d58bed416af6f9d8870227ffdf83fe")));

    /**
     * A guarded call, the interfaces that may declare its targets
     * ({@code null}: any interface) and the public methods of
     * {@code java.lang.Object} it keeps too.
     * <p>
     * The analysis resolves the methods of an interface through
     * {@code Object} first ({@code Reflections.publicMethods} walks the
     * superclass, which the class model gives an interface): when an
     * interface redeclares {@code equals}, {@code hashCode} or
     * {@code toString}, or inherits such a redeclaration, its Method object
     * in the analysis denotes the method of {@code Object}, where
     * {@code Class.getMethods()} gives the interface's own. So a site keeps
     * the public non-final instance methods of {@code Object}, at a site
     * with {@code declarers} only those whose subsignature a declarer
     * declares.
     *
     * @param objectKept the public methods of {@code Object} the site keeps
     */
    record Guarded(Invoke site, @Nullable Set<JClass> declarers, Set<JMethod> objectKept) {
    }

    /** The guarded calls, one per site that is on. */
    private final List<Guarded> guarded;

    private DispatchInterfaceMethods(List<Guarded> guarded) {
        this.guarded = guarded;
    }

    /**
     * Reads the option.
     *
     * @return the rule, or {@code null} when the option is off or both
     * sites stand down (logged)
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler is the
     *                         one that applies the rule (Solar has its own)
     */
    static @Nullable DispatchInterfaceMethods forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), World.get().getOptions().isUseCurrentJRE(),
                List.of(RMI, LOGGING), DispatchInterfaceMethods::sha256OfCurrentJre);
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @param specs      the sites
     * @param digest     the SHA-256 hex digests of class files of the JDK the
     *                   analysis runs on
     * @return the rule, or {@code null} when every site stands down (each
     * logged with its reason) or has no class in the world (logged without
     * the words "stands down": there is no call to guard)
     */
    static @Nullable DispatchInterfaceMethods of(ClassHierarchy hierarchy, boolean currentJre,
                                                 List<Spec> specs, Digest digest) {
        List<Guarded> on = new ArrayList<>();
        for (Spec spec : specs) {
            if (currentJre && hierarchy.getJREClass(spec.owner()) == null) {
                // no class, no call to guard (a reduced scope): the option gives nothing up
                logger.info("{}: {} is not in the world, no call to guard", OPTION, spec.owner());
                continue;
            }
            String reason = standDownReason(hierarchy, currentJre, spec, digest, on);
            if (reason != null) {
                logger.info("{} stands down at {}: {}", OPTION, spec.site(), reason);
            } else {
                Guarded applied = on.get(on.size() - 1);
                logger.info("{}: on, site {} gets only public methods declared by {}", OPTION,
                        applied.site(), spec.bound() == null ? "an interface"
                                : spec.bound() + " or a superinterface of it");
            }
        }
        return on.isEmpty() ? null : new DispatchInterfaceMethods(List.copyOf(on));
    }

    /**
     * @param on receives the guarded call of {@code spec} when it is on
     * @return why the site of {@code spec} stands down (the text of its log
     * line), or {@code null} when it is on
     */
    static @Nullable String standDownReason(ClassHierarchy hierarchy, boolean currentJre, Spec spec,
                                           Digest digest, List<Guarded> on) {
        if (!currentJre) {
            return "the world does not read the JDK the analysis runs on";
        }
        JClass owner = hierarchy.getJREClass(spec.owner());
        if (owner == null) {
            return spec.owner() + " is not in the world";
        }
        String pins = pinMismatch(spec, digest);
        if (pins != null) {
            return pins;
        }
        JField field = owner.getDeclaredField(spec.field());
        if (field == null || field.isStatic() || field.isPublic() || field.isProtected()
                || !field.getType().getName().equals(MAP)) {
            return "no instance field " + spec.field() + " of type " + MAP + " that is neither public nor protected";
        }
        for (StoreField store : RelayIr.accesses(hierarchy, field, RelayIr.packageOf(spec.owner())).stores()) {
            if (store.getRValue().getMethod().getDeclaringClass() != owner) {
                return "field " + spec.field() + " is written outside of " + spec.owner() + ": "
                        + store.getRValue().getMethod();
            }
        }
        Invoke site = siteOf(owner.getDeclaredMethod(Subsignature.get(spec.method())), field);
        if (site == null) {
            return spec.site() + " has no single Method.invoke on what Map.get of field " + spec.field()
                    + " of this returns";
        }
        Set<JClass> declarers = null;
        if (spec.bound() != null) {
            JClass bound = hierarchy.getJREClass(spec.bound());
            if (bound == null || bound.isPhantom() || !bound.isInterface()) {
                return spec.bound() + " is no interface of the world";
            }
            declarers = selfAndSuperinterfaces(bound);
        }
        JClass object = hierarchy.getJREClass(ClassNames.OBJECT);
        if (object == null) {
            return ClassNames.OBJECT + " is not in the world";
        }
        on.add(new Guarded(site, declarers, objectKept(object, declarers)));
        return null;
    }

    /**
     * @return the public non-final instance methods of {@code object} that
     * an interface may redeclare, with {@code declarers} only those whose
     * subsignature a declarer declares
     */
    private static Set<JMethod> objectKept(JClass object, @Nullable Set<JClass> declarers) {
        List<JMethod> kept = new ArrayList<>();
        for (JMethod method : object.getDeclaredMethods()) {
            if (method.isPublic() && !method.isStatic() && !method.isFinal() && !method.isConstructor()
                    && (declarers == null || declaredByAny(declarers, method))) {
                kept.add(method);
            }
        }
        return Set.copyOf(kept);
    }

    private static boolean declaredByAny(Set<JClass> declarers, JMethod method) {
        for (JClass declarer : declarers) {
            if (declarer.getDeclaredMethod(method.getSubsignature()) != null) {
                return true;
            }
        }
        return false;
    }

    /**
     * @return why the class files of {@code spec} are not all those of one
     * pinned JDK build, or {@code null} when they are
     */
    private static @Nullable String pinMismatch(Spec spec, Digest digest) {
        List<String> names = new ArrayList<>(spec.builds().get(0).keySet());
        Collections.sort(names);
        Map<String, String> found = Maps.newLinkedHashMap();
        for (String name : names) {
            String sha;
            try {
                sha = digest.of(spec.module(), name);
            } catch (IOException e) {
                return name + " cannot be read from jrt:/: " + e.getMessage();
            }
            boolean pinned = false;
            for (Map<String, String> build : spec.builds()) {
                pinned |= sha.equals(build.get(name));
            }
            if (!pinned) {
                return "the class file of " + name + " differs from every pin: " + sha;
            }
            found.put(name, sha);
        }
        for (Map<String, String> build : spec.builds()) {
            if (build.equals(found)) {
                return null;
            }
        }
        return "the class files are not all of one pinned JDK build: " + found;
    }

    /**
     * @return the {@code Method.invoke} of {@code method}, when it is the
     * only one and its receiver is defined only by what {@code Map.get} on a
     * load of {@code field} of {@code this} returns, directly or through one
     * cast; else {@code null}. This maps the pinned bytecode to the IR; what
     * the map holds is what the premise and the pins guarantee, not this
     * test.
     */
    private static @Nullable Invoke siteOf(@Nullable JMethod method, JField field) {
        if (method == null || !RelayIr.hasBody(method) || method.isStatic()) {
            return null;
        }
        Invoke site = RelayIr.onlyMethodInvoke(method);
        Var receiver = site == null ? null : RelayIr.base(site);
        if (receiver == null) {
            return null;
        }
        IR ir = method.getIR();
        DefinitionStmt<?, ?> def = RelayIr.throughCast(ir, receiver);
        if (!RelayIr.isCallOf(def, MAP, "get")) {
            return null;
        }
        Var map = RelayIr.base((Invoke) def);
        return map != null && RelayIr.isThisFieldLoad(ir, map, field) ? site : null;
    }

    /**
     * @return {@code intf} and every interface it extends, directly or not
     */
    private static Set<JClass> selfAndSuperinterfaces(JClass intf) {
        List<JClass> seen = new ArrayList<>();
        Deque<JClass> work = new ArrayDeque<>();
        work.add(intf);
        while (!work.isEmpty()) {
            JClass next = work.poll();
            if (!seen.contains(next)) {
                seen.add(next);
                work.addAll(next.getInterfaces());
            }
        }
        return Set.copyOf(seen);
    }

    /**
     * @return whether {@code callSite}, if it is a guarded call, gets no
     * target from a Method object that denotes {@code target}
     */
    boolean drops(Invoke callSite, JMethod target) {
        for (int i = 0; i < guarded.size(); i++) {
            Guarded g = guarded.get(i);
            if (g.site() == callSite) {
                return !admits(g, target);
            }
        }
        return false;
    }

    /**
     * @return whether the guarded call {@code g} keeps a Method object that
     * denotes {@code target}: a method of a phantom class (its modifiers are
     * unknown), a public method of a declaring interface, or one of
     * {@link Guarded#objectKept}
     */
    private static boolean admits(Guarded g, JMethod target) {
        JClass declaring = target.getDeclaringClass();
        if (declaring.isPhantom()) {
            return true;
        }
        if (!target.isPublic()) {
            return false;
        }
        Set<JClass> declarers = g.declarers();
        return (declaring.isInterface() && (declarers == null || declarers.contains(declaring)))
                || g.objectKept().contains(target);
    }

    /**
     * @return the guarded calls, one per site that is on
     */
    List<Guarded> guarded() {
        return guarded;
    }

    /**
     * @return the SHA-256 of the class file of {@code className} in
     * {@code module} of the JDK the analysis runs on, which the world reads
     * when it reads the current JRE
     */
    private static String sha256OfCurrentJre(String module, String className) throws IOException {
        String file = "/modules/" + module + "/" + className.replace('.', '/') + ".class";
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
    }

    /** The SHA-256 hex digest of a class file. */
    @FunctionalInterface
    interface Digest {

        /**
         * @return the digest of the class file of {@code className} in
         * {@code module}
         * @throws IOException if the class file cannot be read
         */
        String of(String module, String className) throws IOException;
    }
}
