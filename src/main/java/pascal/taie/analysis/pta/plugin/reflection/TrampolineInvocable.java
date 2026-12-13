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
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-trampoline-invocable}: the {@code Method.invoke}
 * of the trampoline's {@code invoke} (line 64 of JDK 25
 * {@code MethodUtil.java}) gets no target from a Method object that denotes
 * a method declared by {@code java.lang.reflect.Method},
 * {@code java.security.AccessController} or a class whose name starts with
 * {@code java.lang.invoke.}. The test is on the denoted method, before
 * dispatch on the receiver: a Method of {@code Object.toString} keeps its
 * edge to an override in {@code java.lang.invoke}.
 * <p>
 * No premise: the trampoline's {@code invoke(Method m, Object obj,
 * Object[] params)} first calls its private static
 * {@code ensureInvocableMethod(m)}, which throws for a Method whose
 * {@code getDeclaringClass()} equals {@code AccessController.class} or
 * {@code Method.class}, or whose class name starts with
 * {@code java.lang.invoke.}; then it calls {@code m.invoke(obj, params)}.
 * {@code m} is never reassigned (bytecode: no store to local 0). Only the
 * JDK's own loaders define {@code java.} classes (any other loader gets a
 * {@code SecurityException}), so the class constants and the name test
 * match exactly the JDK classes of those names, and the declaring
 * class of a Method object is the class that declares the method it
 * denotes. Whichever way the trampoline is entered, this code runs before
 * the call.
 * <p>
 * Stands down, with one log line naming the reason, unless the world reads
 * the JDK the analysis runs on, the class files of {@code Trampoline} and
 * {@code MethodUtil} there have one pair of the SHA-256 pins of
 * {@link TrampolineUnnamed#PINS} (JDK 25.0.5 and JDK 17.0.21; the
 * trampoline's bytecode is the same in both), MethodUtil has the shape
 * {@link MethodUtilRelay} reads, and each trampoline method it may call is
 * static, calls {@code ensureInvocableMethod} once on its parameter 0, and
 * has one {@code Method.invoke}, on its parameter 0, which no statement
 * assigns.
 */
final class TrampolineInvocable {

    private static final Logger logger = LoggerFactory.getLogger(TrampolineInvocable.class);

    static final String OPTION = "reflection-trampoline-invocable";

    static final String ENSURE = "ensureInvocableMethod";

    /** The classes whose declared methods the trampoline refuses to invoke. */
    static final Set<String> REFUSED_CLASSES = Set.of(
            "java.lang.reflect.Method", "java.security.AccessController");

    /** The package prefix whose classes' declared methods the trampoline refuses to invoke. */
    static final String REFUSED_PREFIX = "java.lang.invoke.";

    private final Set<Invoke> sites;

    private TrampolineInvocable(Set<Invoke> sites) {
        this.sites = sites;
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
    static @Nullable TrampolineInvocable forSolver(Solver solver) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        if (!"string-constant".equals(solver.getOptions().getString("reflection-inference"))) {
            throw new ConfigException(OPTION + " needs reflection-inference:string-constant");
        }
        return of(solver.getHierarchy(), World.get().getOptions().isUseCurrentJRE(),
                TrampolineUnnamed.PINS);
    }

    /**
     * @param currentJre whether the world reads the JDK the analysis runs on
     * @param pins       the pin maps (class name to SHA-256 hex digest, one
     *                   map per JDK build)
     * @return the rule, or {@code null} when it stands down (logged with its
     * reason)
     */
    static @Nullable TrampolineInvocable of(ClassHierarchy hierarchy, boolean currentJre,
                                            List<Map<String, String>> pins) {
        List<Invoke> sites = new ArrayList<>();
        String reason = standDownReason(hierarchy, currentJre, pins, sites);
        if (reason != null) {
            logger.info("{} stands down: {}", OPTION, reason);
            return null;
        }
        logger.info("{}: on, sites {} get no Method declared by {} or a class named {}*",
                OPTION, sites, REFUSED_CLASSES, REFUSED_PREFIX);
        return new TrampolineInvocable(Set.copyOf(sites));
    }

    /**
     * @param sites receives the trampoline's {@code Method.invoke} sites
     *              when the rule is on
     * @return why the rule stands down (the text of its log line), or
     * {@code null} when it is on
     */
    static @Nullable String standDownReason(ClassHierarchy hierarchy, boolean currentJre,
                                           List<Map<String, String>> pins, List<Invoke> sites) {
        if (!currentJre) {
            return "the world does not read the JDK the analysis runs on";
        }
        if (hierarchy.getJREClass(TrampolineUnnamed.TRAMPOLINE) == null) {
            return TrampolineUnnamed.TRAMPOLINE + " is not in the world";
        }
        Map<String, String> digests = Maps.newMap();
        for (String name : List.of(TrampolineUnnamed.TRAMPOLINE, MethodUtilRelay.UTIL)) {
            try {
                digests.put(name, TrampolineUnnamed.sha256OfCurrentJre(name));
            } catch (IOException e) {
                return name + " cannot be read from jrt:/: " + e.getMessage();
            }
        }
        if (!pins.contains(digests)) {
            return "the class files differ from every pin " + digests;
        }
        RelayShape shape = MethodUtilRelay.read(hierarchy);
        if (shape.mismatch() != null) {
            return "MethodUtil has another shape: " + shape.mismatch();
        }
        if (shape.site() == null || shape.targets().isEmpty()) {
            return "MethodUtil's bounce has no site or no trampoline target";
        }
        for (JMethod trampoline : shape.targets()) {
            Invoke site = siteOf(trampoline);
            if (site == null) {
                return trampoline + " does not call " + ENSURE + " and then Method.invoke"
                        + " on its unassigned parameter 0";
            }
            sites.add(site);
        }
        return null;
    }

    /**
     * @return the {@code Method.invoke} of {@code trampoline}, when it is
     * static, calls {@code ensureInvocableMethod} of its own class once,
     * with its parameter 0, at a lower statement index than its one
     * {@code Method.invoke}, whose receiver is its parameter 0, which no
     * statement assigns; else {@code null}. This maps the pinned bytecode
     * to the IR; that the check runs first on every path is what the
     * SHA-256 pins guarantee, not this test.
     */
    private static @Nullable Invoke siteOf(JMethod trampoline) {
        if (!trampoline.isStatic() || !RelayIr.hasBody(trampoline) || trampoline.getParamCount() < 1) {
            return null;
        }
        Invoke site = RelayIr.onlyMethodInvoke(trampoline);
        IR ir = trampoline.getIR();
        Var m = ir.getParam(0);
        if (site == null || RelayIr.base(site) != m) {
            return null;
        }
        for (Stmt stmt : ir.getStmts()) {
            if (stmt.getDef().filter(m::equals).isPresent()) {
                return null;
            }
        }
        List<Invoke> checks = RelayIr.calls(ir, trampoline.getDeclaringClass().getName(), ENSURE);
        if (checks.size() != 1) {
            return null;
        }
        Invoke check = checks.get(0);
        return check.isStatic() && check.getInvokeExp().getArgCount() == 1
                && check.getInvokeExp().getArg(0) == m
                && check.getIndex() < site.getIndex() ? site : null;
    }

    /**
     * @return whether {@code callSite}, a trampoline site, gets no target
     * from a Method object that denotes {@code target}
     */
    boolean drops(Invoke callSite, JMethod target) {
        return sites.contains(callSite) && isRefused(target.getDeclaringClass());
    }

    /**
     * @return whether {@code ensureInvocableMethod} throws for a Method
     * declared by {@code declaring}
     */
    static boolean isRefused(JClass declaring) {
        String name = declaring.getName();
        return REFUSED_CLASSES.contains(name) || name.startsWith(REFUSED_PREFIX);
    }
}
