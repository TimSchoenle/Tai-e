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

package pascal.taie.analysis.pta.plugin.natives;

import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.flowgraph.FlowKind;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.util.SolverHolder;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;

/**
 * What the virtual machine hands over in the natives of
 * {@code jdk.jfr.internal.JVM}, whose bodies {@code DefaultNativeModel} makes:
 * <ul>
 * <li>{@code getConfiguration} returns what {@code setConfiguration} was
 * given. The class of the call is not regarded: the library makes the
 * configurations of all event classes at one place, so they are one object
 * here anyway.</li>
 * <li>{@code getAllEventClasses} returns a list of the subclasses of
 * {@code jdk.internal.event.Event}. Being in the list starts no class.</li>
 * </ul>
 * Without the modelled bodies (an older library, or native models off) this
 * plugin does nothing.
 */
public class FlightRecorderModel extends SolverHolder implements Plugin {

    private static final String JVM = "jdk.jfr.internal.JVM: ";

    private static final String EVENT = "jdk.internal.event.Event";

    private final @Nullable JMethod setConfiguration;

    private final @Nullable JMethod getConfiguration;

    private final @Nullable JMethod getAllEventClasses;

    private final List<Context> setters = new ArrayList<>();

    private final List<Context> getters = new ArrayList<>();

    FlightRecorderModel(Solver solver) {
        super(solver);
        setConfiguration = modelled("boolean setConfiguration(java.lang.Class,jdk.jfr.internal.event.EventConfiguration)");
        getConfiguration = modelled("java.lang.Object getConfiguration(java.lang.Class)");
        getAllEventClasses = modelled("java.util.List getAllEventClasses()");
    }

    /**
     * @return the native, null if the library has no such one or its body is
     * not modelled: such a body only returns
     */
    private @Nullable JMethod modelled(String subsignature) {
        JMethod method = hierarchy.getJREMethod("<" + JVM + subsignature + ">");
        return method != null && method.isNative() && method.getIR().getStmts().size() > 1
                ? method : null;
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        JMethod method = csMethod.getMethod();
        Context context = csMethod.getContext();
        if (method.equals(setConfiguration)) {
            setters.add(context);
            connect();
        } else if (method.equals(getConfiguration)) {
            getters.add(context);
            connect();
        } else if (method.equals(getAllEventClasses)) {
            addEventClasses(context);
        }
    }

    /**
     * Connects every setter with every getter reached so far. An edge that is
     * there already is not added again.
     */
    private void connect() {
        for (Context setter : setters) {
            for (Context getter : getters) {
                solver.addPFGEdge(csManager.getCSVar(setter, copyOf(setConfiguration).getLValue()),
                        csManager.getCSVar(getter, copyOf(getConfiguration).getRValue()),
                        FlowKind.OTHER);
            }
        }
    }

    private static Copy copyOf(JMethod method) {
        return (Copy) method.getIR().getStmt(0);
    }

    private void addEventClasses(Context context) {
        JClass event = hierarchy.getJREClass(EVENT);
        if (getAllEventClasses == null || event == null) {
            return;
        }
        for (Stmt stmt : getAllEventClasses.getIR()) {
            if (stmt instanceof Invoke invoke && invoke.getMethodRef().getName().equals("add")) {
                Var element = invoke.getInvokeExp().getArg(0);
                for (JClass clazz : hierarchy.getAllSubclassesOf(event)) {
                    if (!clazz.equals(event)) {
                        solver.addVarPointsTo(context, element,
                                heapModel.getConstantObj(ClassLiteral.get(clazz.getType())));
                    }
                }
            }
        }
    }
}
