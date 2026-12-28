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
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.selector.ApplicationMethods;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.InvokeDynamic;
import pascal.taie.ir.exp.InvokeExp;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.RValue;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.DefinitionStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Set;

/**
 * Option {@code reflection-caller-class}:
 * {@code Class.forName(Thread.currentThread().getStackTrace()[2].getClassName())}
 * gives the class that declares the method which called the one that says
 * this. Frame 0 is {@code getStackTrace}, frame 1 the method itself, frame 2
 * its caller. So the results are the classes of the callers in the call
 * graph.
 * <p>
 * Only this exact shape is taken, with every variable written once. The call
 * is answered, and leaves {@link UnresolvedReflection}, only if every caller
 * is application code ({@link ApplicationMethods}) that names the
 * method in an ordinary call: a caller by reflection or through a function
 * object has other frames in between, and a library may do so in ways the
 * call graph shortens. Nor is it answered if
 * there may be a caller that the call graph does not have: the graph has none
 * at all (a static initialiser), the method is an entry point, or it is an
 * instance method that code left out of the analysis could call through a
 * supertype. The classes that are known are results in any case.
 */
class CallerClassNames implements Plugin {

    private static final Logger logger = LoggerFactory.getLogger(CallerClassNames.class);

    /**
     * The frame of the caller.
     */
    private static final int CALLER_FRAME = 2;

    private final Solver solver;

    private final UnresolvedReflection unresolved;

    private final ApplicationMethods application;

    /**
     * The methods that ask for their caller, each with its call of forName.
     */
    private final Map<JMethod, Invoke> asking = Maps.newLinkedHashMap();

    /**
     * The asking methods with a caller whose frame is not known to be 2.
     */
    private final Set<JMethod> open = Sets.newSet();

    /**
     * The asking methods with a caller in the call graph.
     */
    private final Set<JMethod> called = Sets.newSet();

    private final Set<JClass> callers = Sets.newSet();

    CallerClassNames(Solver solver, UnresolvedReflection unresolved,
                     ApplicationMethods application) {
        this.solver = solver;
        this.unresolved = unresolved;
        this.application = application;
    }

    @Override
    public void onNewStmt(Stmt stmt, JMethod container) {
        if (stmt instanceof Invoke call && call.getResult() != null
                && calls(call.getInvokeExp(), "java.lang.Class", "forName")
                && call.getInvokeExp().getArgCount() == 1
                && namesCaller(call.getInvokeExp().getArg(0), container.getIR())) {
            asking.put(container, call);
        }
    }

    /**
     * The solver adds the body of a method before it tells of its first edge.
     */
    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        CSMethod callee = edge.getCallee();
        Invoke forName = asking.get(callee.getMethod());
        if (forName == null) {
            return;
        }
        Invoke call = edge.getCallSite().getCallSite();
        JClass caller = call.getContainer().getDeclaringClass();
        if (!isKnownApplication(call.getContainer()) || call.isDynamic() || !call.getMethodRef()
                .getSubsignature().equals(callee.getMethod().getSubsignature())) {
            open.add(callee.getMethod());
        }
        called.add(callee.getMethod());
        callers.add(caller);
        solver.addVarPointsTo(callee.getContext(), forName.getResult(),
                solver.getHeapModel().getConstantObj(ClassLiteral.get(caller.getType())));
    }

    /**
     * A class whose class path entry is not known may be one of a library, so
     * here, unlike for a context, it is not taken for the application's.
     */
    private boolean isKnownApplication(JMethod caller) {
        return application.test(caller)
                && !application.unknown().contains(caller.getDeclaringClass().getName());
    }

    @Override
    public void onFinish() {
        solver.getCallGraph().entryMethods().map(CSMethod::getMethod).forEach(open::add);
        long uncalled = asking.keySet().stream().filter(m -> !called.contains(m)).count();
        long answered = asking.entrySet().stream()
                .filter(e -> called.contains(e.getKey()) && !open.contains(e.getKey()))
                .filter(e -> e.getKey().isStatic() || e.getKey().isPrivate())
                .filter(e -> unresolved.remove(e.getValue())).count();
        logger.info("reflection-caller-class: {} calls found, {} answered, {} classes of callers,"
                        + " {} of them from no known class path entry, {} calls in methods without a caller",
                asking.size(), answered, callers.size(), application.unknown().size(),
                uncalled);
    }

    /**
     * @throws ConfigException if no call has the shape: the option does nothing
     */
    void requireEffect() {
        if (callers.isEmpty()) {
            throw new ConfigException("reflection-caller-class finds no call in the program");
        }
    }

    private static boolean namesCaller(Var name, IR ir) {
        return only(name, ir) instanceof InvokeExp getClassName
                && calls(getClassName, "java.lang.StackTraceElement", "getClassName")
                && only(receiver(getClassName), ir) instanceof ArrayAccess frame
                && valueOf(frame.getIndex(), ir) instanceof IntLiteral index
                && index.getValue() == CALLER_FRAME
                && only(frame.getBase(), ir) instanceof InvokeExp getStackTrace
                && calls(getStackTrace, "java.lang.Thread", "getStackTrace")
                && only(receiver(getStackTrace), ir) instanceof InvokeExp thread
                && calls(thread, "java.lang.Thread", "currentThread");
    }

    private static @Nullable Var receiver(InvokeExp call) {
        return call instanceof InvokeInstanceExp instance
                ? instance.getBase() : null;
    }

    private static boolean calls(InvokeExp call, String className, String method) {
        return !(call instanceof InvokeDynamic)
                && call.getMethodRef().getDeclaringClass().getName().equals(className)
                && call.getMethodRef().getName().equals(method);
    }

    private static @Nullable Object valueOf(Var var, IR ir) {
        return var.isConst() ? var.getConstValue() : only(var, ir);
    }

    /**
     * @return what the variable is set to if it is set in one place only,
     * otherwise null
     */
    private static @Nullable RValue only(@Nullable Var var, IR ir) {
        RValue found = null;
        for (Stmt stmt : ir) {
            if (var != null && stmt instanceof DefinitionStmt<?, ?> definition
                    && definition.getLValue() == var) {
                if (found != null) {
                    return null;
                }
                found = definition.getRValue();
            }
        }
        return found;
    }
}
