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

package pascal.taie.analysis.pta.plugin;

import org.jspecify.annotations.Nullable;
import pascal.taie.World;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.HeapModel;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.EntryPoint;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.core.solver.SpecifiedParamProvider;
import pascal.taie.analysis.pta.plugin.exception.CSMethodThrowResult;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.StringLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.ExceptionNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Sets;

import java.util.List;
import java.util.Set;
import java.util.stream.Stream;

import static java.util.Objects.requireNonNull;
import static pascal.taie.util.collection.CollectionUtils.getFirst;

/**
 * Models initialization of system thread group, main thread group,
 * main thread, and some Thread APIs.
 */
public class ThreadHandler implements Plugin {

    /**
     * Option (default {@code false}): Thread.currentThread() also gives its
     * callers the threads that Thread.setCurrentThread(Thread) was called
     * with. The virtual machine makes such a thread the current one; a
     * virtual thread becomes current in no other way, as it has a start
     * method of its own. The native methods that the analysis models by a
     * call of currentThread() do not get them: currentCarrierThread() and
     * getThreads() give platform threads only, which are started. Only adds
     * facts. Not seen: the call of Thread.currentThread() by a method handle.
     */
    static final String SET_THREADS_OPTION = "current-thread-set-threads";

    private Solver solver;

    private ClassHierarchy hierarchy;

    /**
     * This variables of the methods a thread is started with: Thread.start(),
     * and Thread.start0(), which a thread of a container is started with by
     * Thread.start(ThreadContainer).
     */
    private Set<Var> threadStartThis;

    /**
     * Set of running threads.
     */
    private PointsToSet runningThreads;

    /**
     * Represent Thread.currentThread.
     */
    private JMethod currentThread;

    /**
     * Return variable of Thread.currentThread().
     */
    private Var currentThreadReturn;

    /**
     * The main thread, or null without implicit entries.
     */
    private Obj mainThread;

    /**
     * The exceptions of the main method, or of the initialization of the main
     * class, that were passed to Thread.dispatchUncaughtException(Throwable).
     */
    private final Set<CSObj> dispatchedExceptions = Sets.newHybridSet();

    /**
     * The exceptions of the initialization of the main class that were passed
     * to the constructor of ExceptionInInitializerError.
     */
    private final Set<CSObj> initializerExceptions = Sets.newHybridSet();

    /**
     * Thread.dispatchUncaughtException(Throwable).
     */
    private JMethod dispatchUncaught;

    /**
     * The constructor the virtual machine makes an ExceptionInInitializerError
     * with, or null if the program does not have it.
     */
    private JMethod initializerError;

    /**
     * The exceptions that the virtual machine makes itself, so that no throw
     * statement throws them.
     */
    private static final List<String> MADE_BY_VM = Stream.of(
            "AbstractMethodError", "ArithmeticException",
            "ArrayIndexOutOfBoundsException", "ArrayStoreException",
            "BootstrapMethodError", "ClassCastException",
            "ClassCircularityError", "ClassFormatError",
            "ExceptionInInitializerError", "IllegalAccessError",
            "IllegalMonitorStateException", "IncompatibleClassChangeError",
            "InstantiationError", "InternalError", "LinkageError",
            "NegativeArraySizeException", "NoClassDefFoundError",
            "NoSuchFieldError", "NoSuchMethodError", "NullPointerException",
            "OutOfMemoryError", "StackOverflowError", "UnsatisfiedLinkError",
            "UnsupportedClassVersionError", "VerifyError"
    ).map("java.lang."::concat).toList();

    /**
     * Contexts of Thread.currentThread().
     */
    private final Set<Context> currentThreadContexts = Sets.newHybridSet();

    /**
     * The parameter of Thread.setCurrentThread(Thread), or null without the
     * option {@link #SET_THREADS_OPTION} or the method (since Java 19).
     */
    private @Nullable Var setThread;

    /**
     * The threads that Thread.setCurrentThread(Thread) was called with.
     */
    private PointsToSet setThreads;

    /**
     * The results of the calls of Thread.currentThread() that get
     * {@link #setThreads}.
     */
    private final Set<CSVar> currentThreadResults = Sets.newSet();

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
        runningThreads = solver.makePointsToSet();
        hierarchy = solver.getHierarchy();
        threadStartThis = Sets.newHybridSet();
        threadStartThis.add(requireNonNull(
                hierarchy.getJREMethod("<java.lang.Thread: void start()>"))
                .getIR()
                .getThis());
        JMethod start0 = hierarchy.getJREMethod("<java.lang.Thread: void start0()>");
        if (start0 != null) { // since Java 5
            threadStartThis.add(start0.getIR().getThis());
        }
        currentThread = hierarchy.getJREMethod(
                "<java.lang.Thread: java.lang.Thread currentThread()>");
        currentThreadReturn = getFirst(requireNonNull(currentThread)
                .getIR()
                .getReturnVars());
        setThreads = solver.makePointsToSet();
        JMethod setCurrentThread = solver.getOptions().getBoolean(SET_THREADS_OPTION)
                ? hierarchy.getJREMethod(
                        "<java.lang.Thread: void setCurrentThread(java.lang.Thread)>")
                : null;
        setThread = setCurrentThread == null ? null : setCurrentThread.getIR().getParam(0);
    }

    @Override
    public void onStart() {
        if (!solver.getOptions().getBoolean("implicit-entries")) {
            return;
        }
        TypeSystem typeSystem = solver.getTypeSystem();
        HeapModel heapModel = solver.getHeapModel();

        // setup system thread group
        JMethod threadGroupInit = requireNonNull(
                hierarchy.getJREMethod("<java.lang.ThreadGroup: void <init>()>"));
        ClassType threadGroup = typeSystem.getClassType(ClassNames.THREAD_GROUP);
        Obj systemThreadGroup = heapModel.getMockObj(Descriptor.ENTRY_DESC,
                "<system-thread-group>", threadGroup);
        solver.addEntryPoint(new EntryPoint(threadGroupInit,
                new SpecifiedParamProvider.Builder(threadGroupInit)
                        .addThisObj(systemThreadGroup)
                        .build()));

        // setup main thread group
        JMethod threadGroupInit2 = requireNonNull(
                hierarchy.getJREMethod("<java.lang.ThreadGroup: void <init>(java.lang.ThreadGroup,java.lang.String)>"));
        Obj mainThreadGroup = heapModel.getMockObj(Descriptor.ENTRY_DESC,
                "<main-thread-group>", threadGroup);
        Obj main = heapModel.getConstantObj(StringLiteral.get("main"));
        solver.addEntryPoint(new EntryPoint(threadGroupInit2,
                new SpecifiedParamProvider.Builder(threadGroupInit2)
                        .addThisObj(mainThreadGroup)
                        .addParamObj(0, systemThreadGroup)
                        .addParamObj(1, main)
                        .build()));

        // setup main thread
        JMethod threadInit = requireNonNull(
                hierarchy.getJREMethod("<java.lang.Thread: void <init>(java.lang.ThreadGroup,java.lang.String)>"));
        mainThread = heapModel.getMockObj(Descriptor.ENTRY_DESC,
                "<main-thread>", typeSystem.getClassType(ClassNames.THREAD));
        solver.addEntryPoint(new EntryPoint(threadInit,
                new SpecifiedParamProvider.Builder(threadInit)
                        .addThisObj(mainThread)
                        .addParamObj(0, mainThreadGroup)
                        .addParamObj(1, main)
                        .build()));

        // The main thread is never explicitly started, which would make it a
        // RunningThread. Therefore, we make it a running thread explicitly.
        Context ctx = solver.getContextSelector().getEmptyContext();
        runningThreads.addObject(
                solver.getCSManager().getCSObj(ctx, mainThread));
        endMainThread();
    }

    /**
     * The virtual machine ends the main thread as any other thread: it passes
     * what the main method and the initialization of the main class throw to
     * dispatchUncaughtException (started threads: the native model of
     * Thread.start0()) and calls exit. The exceptions it makes itself reach
     * dispatchUncaughtException as the main thread's, for every thread: the
     * parameter of the method is one variable.
     */
    private void endMainThread() {
        JMethod exit = requireNonNull(
                hierarchy.getJREMethod("<java.lang.Thread: void exit()>"));
        solver.addEntryPoint(new EntryPoint(exit,
                new SpecifiedParamProvider.Builder(exit)
                        .addThisObj(mainThread)
                        .build()));
        dispatchUncaught = hierarchy.getJREMethod(
                "<java.lang.Thread: void dispatchUncaughtException(java.lang.Throwable)>");
        if (dispatchUncaught == null) { // before Java 5
            return;
        }
        SpecifiedParamProvider.Builder params =
                new SpecifiedParamProvider.Builder(dispatchUncaught)
                        .addThisObj(mainThread);
        for (String name : MADE_BY_VM) {
            if (hierarchy.getJREClass(name) != null) {
                Obj made = makeException(name, params);
                params.addParamObj(0, made);
                if (name.equals(ExceptionNames.EXCEPTION_IN_INITIALIZER_ERROR)) {
                    makeInitializerError(made);
                }
            }
        }
        solver.addEntryPoint(new EntryPoint(dispatchUncaught, params.build()));
    }

    /**
     * Makes an exception as the virtual machine does, which calls no
     * constructor: with a message, and with itself as its cause.
     */
    private Obj makeException(String name, SpecifiedParamProvider.Builder params) {
        TypeSystem typeSystem = solver.getTypeSystem();
        HeapModel heapModel = solver.getHeapModel();
        Obj made = heapModel.getMockObj(Descriptor.ENTRY_DESC,
                "<made-by-vm>", typeSystem.getClassType(name));
        params.addFieldObj(made, requireNonNull(hierarchy.getJREField(
                        "<java.lang.Throwable: java.lang.String detailMessage>")),
                heapModel.getMockObj(Descriptor.ENTRY_DESC,
                        "<message-of-vm>", typeSystem.getClassType(ClassNames.STRING)));
        params.addFieldObj(made, requireNonNull(hierarchy.getJREField(
                "<java.lang.Throwable: java.lang.Throwable cause>")), made);
        return made;
    }

    private void makeInitializerError(Obj made) {
        initializerError = hierarchy.getJREMethod(
                "<java.lang.ExceptionInInitializerError: void <init>(java.lang.Throwable)>");
        if (initializerError != null) {
            solver.addEntryPoint(new EntryPoint(initializerError,
                    new SpecifiedParamProvider.Builder(initializerError)
                            .addThisObj(made)
                            .build()));
        }
    }

    @Override
    public void onPhaseFinish() {
        JMethod main = World.get().getMainMethod();
        if (dispatchUncaught == null || main == null) {
            return;
        }
        Context ctx = solver.getContextSelector().getEmptyContext();
        for (CSObj exception : mayThrow(ctx, main)) {
            if (dispatchedExceptions.add(exception)) {
                solver.addVarPointsTo(ctx, dispatchUncaught.getIR().getParam(0), exception);
            }
        }
        // the initialization of a class initializes its superclasses, and
        // passes an error on as it is, but an exception in an error
        for (JClass type = main.getDeclaringClass(); type != null; type = type.getSuperClass()) {
            JMethod initializer = type.getClinit();
            if (initializer == null) {
                continue;
            }
            for (CSObj exception : mayThrow(ctx, initializer)) {
                if (dispatchedExceptions.add(exception)) {
                    solver.addVarPointsTo(ctx, dispatchUncaught.getIR().getParam(0), exception);
                }
                if (initializerError != null && initializerExceptions.add(exception)) {
                    solver.addVarPointsTo(ctx, initializerError.getIR().getParam(0), exception);
                }
            }
        }
    }

    private Set<CSObj> mayThrow(Context context, JMethod method) {
        CSMethodThrowResult thrown = solver.getCSManager()
                .getCSMethod(context, method).getThrowResult();
        return thrown == null ? Set.of() : Set.copyOf(thrown.mayThrowUncaught());
    }

    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (threadStartThis.contains(csVar.getVar())) {
            // Add new reachable thread objects to set of running threads,
            // and propagate the thread objects to return variable of
            // Thread.currentThread().
            // Since multiple threads may execute this method and
            // this.handleNewCSMethod(), we need to synchronize reads/writes
            // on runningThreads and currentThreadContexts, so we put these
            // operations in synchronized block.
            // Note that this *only* blocks when @this of a start method changes,
            // which is rare, thur, it should not affect concurrency much.
            synchronized (this) {
                if (runningThreads.addAll(pts)) {
                    currentThreadContexts.forEach(context ->
                            solver.addVarPointsTo(context, currentThreadReturn, pts));
                }
            }
        }
        if (setThread != null && setThread == csVar.getVar()) {
            synchronized (this) {
                if (setThreads.addAll(pts)) {
                    currentThreadResults.forEach(result -> solver.addPointsTo(result, pts));
                }
            }
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        if (setThread == null || !edge.getCallee().getMethod().equals(currentThread)) {
            return;
        }
        CSCallSite callSite = edge.getCallSite();
        Var result = callSite.getCallSite().getResult();
        if (result == null || callSite.getContainer().getMethod().isNative()) {
            return;
        }
        CSVar csResult = solver.getCSManager().getCSVar(callSite.getContext(), result);
        synchronized (this) {
            if (currentThreadResults.add(csResult) && !setThreads.isEmpty()) {
                solver.addPointsTo(csResult, setThreads);
            }
        }
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (csMethod.getMethod().equals(currentThread)) {
            // When a new CS Thread.currentThread() is reachable, we propagate
            // all running threads to its return variable.
            // Ideally, we should only return the real *current* thread object,
            // which may require complicated thread analysis. So currently,
            // we just return all running threads for soundness.
            synchronized (this) {
                Context context = csMethod.getContext();
                currentThreadContexts.add(context);
                solver.addVarPointsTo(context, currentThreadReturn, runningThreads);
            }
        }
    }
}
