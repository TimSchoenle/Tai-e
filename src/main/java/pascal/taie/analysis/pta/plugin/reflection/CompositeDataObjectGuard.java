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
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;

import java.io.IOException;
import java.net.URI;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.ArrayList;
import java.util.List;

/**
 * Option {@code reflection-composite-data-object-guard}: the
 * {@code Method.invoke} of
 * {@code javax.management.openmbean.CompositeDataInvocationHandler#invoke}
 * (line 174 of JDK 25 {@code CompositeDataInvocationHandler.java},
 * {@code method.invoke(this, args)}) gets a target only from a Method object
 * that denotes a method declared by {@code java.lang.Object}. The test is on
 * the denoted method, before dispatch on the receiver.
 * <p>
 * No premise: in the bytecode of {@code invoke(Object, Method, Object[])}
 * (JDK 25.0.5 and 17.0.21, the same instructions) the one
 * {@code Method.invoke} (bci 114, receiver local 2, the parameter
 * {@code method}) lies in the block that starts after
 * {@code method.getDeclaringClass()} is compared with the class constant
 * {@code java.lang.Object} ({@code if_acmpne} at bci 12 jumps past the
 * block, to bci 118); every jump into the block comes from inside it, the
 * method has no exception handler, and no instruction stores local 2.
 * {@code Method} is final and its {@code getDeclaringClass()} returns the
 * class that declares the method the object denotes; only the JDK's own
 * loaders define {@code java.} classes, so the constant is the JDK's
 * {@code Object}. A Method declared elsewhere (such as
 * {@code AccessibleObject.setAccessible(AccessibleObject[], boolean)}, which
 * without the option reaches this site and opens every member) makes
 * {@code invoke} leave the block before the call.
 * <p>
 * Stands down, with one log line naming the reason, unless the world reads
 * the JDK the analysis runs on, the class file of
 * {@code CompositeDataInvocationHandler} there has one of the SHA-256 pins
 * {@link #PINS} (JDK 25.0.5 and JDK 17.0.21), and its {@code invoke} has one
 * {@code Method.invoke}, on its parameter 1, which no statement assigns,
 * after a call of {@code Method.getDeclaringClass} on that parameter.
 */
final class CompositeDataObjectGuard {

    private static final Logger logger = LoggerFactory.getLogger(CompositeDataObjectGuard.class);

    static final String OPTION = "reflection-composite-data-object-guard";

    static final String HANDLER = "javax.management.openmbean.CompositeDataInvocationHandler";

    static final String INVOKE = "java.lang.Object invoke(java.lang.Object,java.lang.reflect.Method,"
            + "java.lang.Object[])";

    /** The module of {@link #HANDLER}. */
    private static final String MODULE = "java.management";

    /**
     * The SHA-256 digests of the class file of {@link #HANDLER}: JDK 25.0.5
     * and JDK 17.0.21 (the same bytecode of {@code invoke}).
     */
    static final List<String> PINS = List.of(
            "f65db0926610d6de3b833a0e99ca9e2d3ab782bbab1a8eb62e1365181d1dd111",
            "fe54ad88753e6408314f6759ea80e1391e6fc040abf5e940a8c79c69c7d33ba0");

    /** The guarded {@code Method.invoke}. */
    private final Invoke site;

    private CompositeDataObjectGuard(Invoke site) {
        this.site = site;
    }

    /**
     * Reads the option.
     *
     * @return the rule, or {@code null} when the option is off or the rule
     * stands down (logged)
     * @throws ConfigException if the option is on without string-constant
     *                         inference, whose Method.invoke handler is the
     *                         one that applies the rule (Solar has its own)
     */
    static @Nullable CompositeDataObjectGuard forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), World.get().getOptions().isUseCurrentJRE(),
                PINS, CompositeDataObjectGuard::sha256OfCurrentJre);
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @param pins       the accepted SHA-256 hex digests of the class file
     * @param digest     the SHA-256 hex digest of the class file of a class
     *                   name in the JDK the analysis runs on
     * @return the rule, or {@code null} when it stands down (logged with its
     * reason)
     */
    static @Nullable CompositeDataObjectGuard of(ClassHierarchy hierarchy, boolean currentJre,
                                                 List<String> pins, Digest digest) {
        List<Invoke> sites = new ArrayList<>();
        String reason = standDownReason(hierarchy, currentJre, pins, digest, sites);
        if (reason != null) {
            logger.info("{} stands down: {}", OPTION, reason);
            return null;
        }
        logger.info("{}: on, site {} gets only Methods declared by {}", OPTION, sites.get(0), ClassNames.OBJECT);
        return new CompositeDataObjectGuard(sites.get(0));
    }

    /**
     * @param sites  receives the guarded {@code Method.invoke} when the rule
     *               is on
     * @return why the rule stands down (the text of its log line), or
     * {@code null} when it is on
     */
    static @Nullable String standDownReason(ClassHierarchy hierarchy, boolean currentJre,
                                           List<String> pins, Digest digest,
                                           List<Invoke> sites) {
        if (!currentJre) {
            return "the world does not read the JDK the analysis runs on";
        }
        JClass handler = hierarchy.getJREClass(HANDLER);
        if (handler == null) {
            return HANDLER + " is not in the world";
        }
        String sha;
        try {
            sha = digest.of(HANDLER);
        } catch (IOException e) {
            return HANDLER + " cannot be read from jrt:/: " + e.getMessage();
        }
        if (!pins.contains(sha)) {
            return "the class file differs from every pin: " + sha;
        }
        JMethod invoke = handler.getDeclaredMethod(Subsignature.get(INVOKE));
        if (invoke == null || !RelayIr.hasBody(invoke)) {
            return HANDLER + " has no " + INVOKE + " with a body";
        }
        Invoke site = siteOf(invoke);
        if (site == null) {
            return HANDLER + "#invoke has no Method.invoke on its unassigned parameter 1"
                    + " after Method.getDeclaringClass on it";
        }
        sites.add(site);
        return null;
    }

    /**
     * @return the {@code Method.invoke} of {@code invoke}, when it is the
     * only one, its receiver is parameter 1, which no statement assigns, and
     * one {@code Method.getDeclaringClass} on parameter 1 comes at a lower
     * statement index; else {@code null}. This maps the pinned bytecode to
     * the IR; that the call runs only when the declaring class is
     * {@code Object} is what the SHA-256 pins guarantee, not this test.
     */
    static @Nullable Invoke siteOf(JMethod invoke) {
        if (!RelayIr.hasBody(invoke) || invoke.getParamCount() != 3) {
            return null;
        }
        Invoke site = RelayIr.onlyMethodInvoke(invoke);
        IR ir = invoke.getIR();
        Var method = ir.getParam(1);
        if (site == null || RelayIr.base(site) != method) {
            return null;
        }
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().filter(method::equals).isPresent()) {
                return null;
            }
        }
        List<Invoke> checks = RelayIr.calls(ir, ClassNames.METHOD, "getDeclaringClass").stream()
                .filter(check -> RelayIr.base(check) == method)
                .toList();
        return checks.size() == 1 && checks.get(0).getIndex() < site.getIndex() ? site : null;
    }

    /**
     * @return whether {@code callSite}, the guarded site, gets no target from
     * a Method object that denotes {@code target}
     */
    boolean drops(Invoke callSite, JMethod target) {
        return callSite == site && !ClassNames.OBJECT.equals(target.getDeclaringClass().getName());
    }

    /**
     * @return the SHA-256 of the class file of {@code className} in
     * {@code java.management} of the JDK the analysis runs on, which the
     * world reads when it reads the current JRE
     */
    private static String sha256OfCurrentJre(String className) throws IOException {
        String file = "/modules/" + MODULE + "/" + className.replace('.', '/') + ".class";
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(
                FileSystems.getFileSystem(URI.create("jrt:/")).getPath(file)));
    }

    /** The SHA-256 hex digest of a class file. */
    @FunctionalInterface
    interface Digest {

        /**
         * @return the digest of the class file of {@code className}
         * @throws IOException if the class file cannot be read
         */
        String of(String className) throws IOException;
    }
}
