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

import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.solver.EmptyParamProvider;
import pascal.taie.analysis.pta.core.solver.EntryPoint;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.JMethod;

import java.util.List;
import java.util.Objects;

/**
 * Analyses, of the whole JDK, only the bodies of
 * {@code ManagementFactoryHelper$LoggingMXBeanAccess} (from its two methods
 * that use {@code loadLoggingClass}), of its only user
 * {@code ManagementFactoryHelper$PlatformLoggingImpl} (from the method that
 * makes the instance, and every method, on that instance) and of the classes
 * its values go through: {@code HashMap}, {@code Collections},
 * {@code LogManager} and {@code Logging}, and {@code AccessController},
 * through which older JDKs call {@code Class.forName}.
 */
public class LoggingMXBeanAccessPlugin implements Plugin {

    static final String ACCESS = "sun.management.ManagementFactoryHelper$LoggingMXBeanAccess";

    static final String GET_IMPLEMENTATION =
            "<" + ACCESS + ": java.lang.Object getMXBeanImplementation()>";

    static final String INIT_METHOD_MAP =
            "<" + ACCESS + ": java.util.Map initMethodMap(java.lang.Object)>";

    private static final String USER = "sun.management.ManagementFactoryHelper$PlatformLoggingImpl";

    private static final String NEW_USER = "<" + USER + ": " + USER + " getInstance()>";

    private Solver solver;

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        solver.getHierarchy().allClasses()
                .filter(c -> !isAnalysed(c.getName()))
                .forEach(c -> c.getDeclaredMethods().forEach(solver::addIgnoredMethod));
        addEntry(GET_IMPLEMENTATION);
        addEntry(INIT_METHOD_MAP);
        addEntry(NEW_USER);
        methodsOfUser().forEach(this::addEntry);
    }

    /**
     * Gives the instance to every method of its class.
     */
    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        JMethod newUser = Objects.requireNonNull(solver.getHierarchy().getMethod(NEW_USER), NEW_USER);
        if (newUser.getIR().getReturnVars().contains(csVar.getVar())) {
            methodsOfUser().forEach(method -> solver.addVarPointsTo(
                    csVar.getContext(), method.getIR().getThis(), pts));
        }
    }

    private List<JMethod> methodsOfUser() {
        return Objects.requireNonNull(solver.getHierarchy().getClass(USER), USER)
                .getDeclaredMethods().stream()
                .filter(m -> !m.isStatic() && !m.isConstructor() && !m.isAbstract())
                .toList();
    }

    /**
     * Analyses class {@code LoggingAccessPollution} of the tests too, from
     * its method {@code pollute}: it puts other Method objects into a
     * {@code HashMap}.
     */
    public static class Polluted extends LoggingMXBeanAccessPlugin {

        @Override
        public void onStart() {
            super.onStart();
            addEntry("<LoggingAccessPollution: void pollute()>");
        }

        @Override
        boolean isAnalysed(String name) {
            return super.isAnalysed(name) || name.equals("LoggingAccessPollution");
        }
    }

    /**
     * {@link Polluted} without the body of {@code LogManager}, so that the
     * implementation object of LoggingMXBeanAccess is missing.
     */
    public static class PollutedWithoutImplementation extends Polluted {

        @Override
        boolean isAnalysed(String name) {
            return super.isAnalysed(name) && !name.equals("java.util.logging.LogManager");
        }
    }

    boolean isAnalysed(String name) {
        return name.startsWith(ACCESS)
                || name.equals(USER)
                || isOrIn(name, "java.util.HashMap")
                || isOrIn(name, "java.util.Collections")
                || name.equals("java.util.logging.LogManager")
                || name.equals("java.util.logging.Logging")
                || name.equals("java.security.AccessController");
    }

    private static boolean isOrIn(String name, String outer) {
        return name.equals(outer) || name.startsWith(outer + "$");
    }

    void addEntry(String signature) {
        addEntry(Objects.requireNonNull(
                solver.getHierarchy().getMethod(signature), signature));
    }

    private void addEntry(JMethod method) {
        solver.addEntryPoint(new EntryPoint(method, EmptyParamProvider.get()));
    }
}
