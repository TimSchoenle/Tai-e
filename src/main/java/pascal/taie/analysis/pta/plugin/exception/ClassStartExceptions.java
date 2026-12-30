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

package pascal.taie.analysis.pta.plugin.exception;

import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.InstanceField;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.stmt.FieldStmt;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.SetEx;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Supplier;

/**
 * What the start of a class (its initialization, JVM Spec. 5.5) hands to the
 * place that asks for it (option {@code class-start-exceptions}). A
 * {@code <clinit>} has no call edge, so without this no exception it lets out
 * reaches a handler.
 * <p>
 * <b>What.</b> Each class with a {@code <clinit>} may fail to start, also by
 * an exception that the JVM throws itself, which the analysis does not see.
 * So each such class has two objects, whatever its {@code <clinit>} is seen to
 * throw:
 * <ul>
 * <li>one {@code ExceptionInInitializerError}, which the first use throws; its
 * cause holds the exceptions the {@code <clinit>} lets out that are no
 * {@code Error}. <b>That cause is open:</b> the exceptions of the JVM itself
 * may be there too. Whoever needs the whole set must stop at an object with
 * {@link #DESCRIPTOR};</li>
 * <li>one {@code NoClassDefFoundError}, which every later use throws. In the
 * JVM its cause is an {@code ExceptionInInitializerError} that the VM makes
 * without a cause; here it is the one of the first use, which only holds
 * more.</li>
 * </ul>
 * An {@code Error} of the {@code <clinit>} goes on as it is. Both objects have
 * a message of unknown value.
 * <p>
 * <b>Where.</b> At the place that asks for the start: a {@code new}, an access
 * of a static field, and the call site of each call edge that hands exceptions
 * on into a static method or a constructor, each for the class that declares
 * what is used. At a reflective call the member object decides, whether or not
 * the call then finds a target ({@link ClassStartPlaces}), and besides it each
 * edge into a constructor: a call that only the cast of its result answers has
 * no member object. A class starts its superclasses and those of
 * their interfaces that declare a non-abstract, non-static method; an
 * interface starts no other one.
 * <p>
 * The analysis has no order in time, so a place gets the errors of the first
 * and of a later use. Only code of a class whose start includes that of the
 * other one runs never at its first use, and gets the error of a later use
 * alone.
 * <p>
 * <b>When.</b> Each error goes to most methods of the program. So a class
 * keeps what waits for its places, once for all of them, until
 * {@link #handOver} asks for it.
 */
final class ClassStartExceptions {

    /**
     * The objects made here; their allocation is the class that failed.
     */
    static final Descriptor DESCRIPTOR = () -> "ClassStartExceptionObj";

    private static final Descriptor MESSAGE = () -> "ClassStartMessageObj";

    private static final String FIRST = "java.lang.ExceptionInInitializerError";

    private static final String LATER = "java.lang.NoClassDefFoundError";

    private static final Subsignature MESSAGE_INIT =
            Subsignature.get("void <init>(java.lang.String)");

    /**
     * Receives exceptions that a statement may throw.
     */
    @FunctionalInterface
    interface Sink {
        void thrown(CSMethod csMethod, Stmt stmt, Set<CSObj> exceptions);
    }

    /**
     * A statement that starts {@code cls} where it stands.
     */
    private record Use(Stmt stmt, JClass cls) {
    }

    private record Place(CSMethod csMethod, Stmt stmt) {
    }

    /**
     * One class with a {@code <clinit>}, once a place asks for its start.
     */
    private static final class Start {

        /**
         * What a place throws that may be the first use.
         */
        private final SetEx<CSObj> any;

        /**
         * What a place throws that cannot be the first use.
         */
        private final SetEx<CSObj> later;

        /**
         * The cause of the error of the first use.
         */
        private final InstanceField cause;

        /**
         * The places that throw {@link #any}, in the order they were found.
         */
        private final List<Place> places = new ArrayList<>();

        /**
         * The elements of {@link #places}.
         */
        private final Set<Place> known = Sets.newSet();

        /**
         * How many of {@link #places} got {@link #any}, but for {@link #news}.
         */
        private int served;

        /**
         * The errors that the served places did not get yet.
         */
        private SetEx<CSObj> news;

        /**
         * The places that did not get {@link #later} yet, which never grows.
         */
        private List<Place> laterPlaces = new ArrayList<>();

        /**
         * Whether this start is in {@link ClassStartExceptions#waiting}.
         */
        private boolean isWaiting;

        private Start(SetEx<CSObj> any, SetEx<CSObj> later, InstanceField cause,
                      SetEx<CSObj> news) {
            this.any = any;
            this.later = later;
            this.cause = cause;
            this.news = news;
        }
    }

    private final Solver solver;

    private final CSManager csManager;

    private final Supplier<SetEx<CSObj>> setFactory;

    private final Type error;

    private final Type string;

    private final JClass first;

    private final JClass later;

    private final JField cause;

    private final JField message;

    private final Map<JClass, Start> starts = Maps.newMap();

    /**
     * The starts whose places did not get everything yet.
     */
    private List<Start> waiting = new ArrayList<>();

    /**
     * Map from a class to the classes with a {@code <clinit>} that start with
     * it, itself included.
     */
    private final Map<JClass, Set<JClass>> startsWith = Maps.newMap();

    /**
     * Map from a method to the statements that start a class by themselves;
     * without the methods that have none.
     */
    private final Map<JMethod, List<Use>> uses = Maps.newMap();

    ClassStartExceptions(Solver solver, Supplier<SetEx<CSObj>> setFactory) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.setFactory = setFactory;
        this.first = jreClass(FIRST);
        this.later = jreClass(LATER);
        JClass throwable = jreClass("java.lang.Throwable");
        this.error = jreClass("java.lang.Error").getType();
        this.string = jreClass("java.lang.String").getType();
        this.cause = ExceptionWrappers.causeField(first);
        // the VM fills the cause of the other error itself: the same field
        if (!cause.getDeclaringClass().equals(throwable)) {
            throw new IllegalStateException(FIRST + " keeps its cause in " + cause);
        }
        this.message = ExceptionWrappers.storedIn(
                Objects.requireNonNull(throwable.getDeclaredMethod(MESSAGE_INIT)), 0);
    }

    private JClass jreClass(String name) {
        return Objects.requireNonNull(solver.getHierarchy().getJREClass(name), name);
    }

    /**
     * Finds the statements of {@code method} that start a class by themselves.
     */
    void onNewMethod(JMethod method) {
        List<Use> found = new ArrayList<>();
        for (Stmt stmt : method.getIR()) {
            JClass cls = null;
            if (stmt instanceof New made) {
                if (made.getRValue().getType() instanceof ClassType type) {
                    cls = type.getJClass();
                }
            } else if (stmt instanceof FieldStmt<?, ?> access && access.isStatic()) {
                JField field = access.getFieldRef().resolveNullable();
                cls = field == null ? null : field.getDeclaringClass();
            }
            if (cls != null && !startsWith(cls).isEmpty()) {
                found.add(new Use(stmt, cls));
            }
        }
        if (!found.isEmpty()) {
            uses.put(method, List.copyOf(found));
        }
    }

    void onNewCSMethod(CSMethod csMethod) {
        uses.getOrDefault(csMethod.getMethod(), List.of())
                .forEach(use -> mayStart(csMethod, use.stmt(), use.cls()));
    }

    /**
     * For a call edge that hands exceptions on, or a reflective one into a
     * constructor.
     */
    void onNewCallEdge(CSCallSite callSite, JMethod callee) {
        if ((callee.isStatic() || callee.isConstructor())
                && !startsWith(callee.getDeclaringClass()).isEmpty()) {
            mayStart(callSite.getContainer(), callSite.getCallSite(), callee.getDeclaringClass());
        }
    }

    /**
     * {@code stmt} of {@code csMethod} may start {@code cls}.
     */
    void mayStart(CSMethod csMethod, Stmt stmt, JClass cls) {
        Set<JClass> own = startsWith(csMethod.getMethod().getDeclaringClass());
        for (JClass started : startsWith(cls)) {
            Start start = start(started);
            Place place = new Place(csMethod, stmt);
            if (own.contains(started)) {
                start.laterPlaces.add(place);
                await(start);
            } else if (start.known.add(place)) {
                start.places.add(place);
                await(start);
            }
        }
    }

    private void await(Start start) {
        if (!start.isWaiting) {
            start.isWaiting = true;
            waiting.add(start);
        }
    }

    /**
     * Hands to the places what they did not get yet. The sets are read during
     * the call of {@code sink} only. What {@code sink} makes known by
     * {@link #onUncaught} goes out in this call or waits for the next one.
     *
     * @return whether anything waited
     */
    boolean handOver(Sink sink) {
        if (waiting.isEmpty()) {
            return false;
        }
        List<Start> now = waiting;
        waiting = new ArrayList<>();
        for (Start start : now) {
            // what comes from here on waits anew
            start.isWaiting = false;
            SetEx<CSObj> news = start.news;
            start.news = setFactory.get();
            int served = start.served;
            start.served = start.places.size();
            List<Place> laterPlaces = start.laterPlaces;
            start.laterPlaces = new ArrayList<>();
            if (!news.isEmpty()) {
                for (int i = 0; i < served; ++i) {
                    Place place = start.places.get(i);
                    sink.thrown(place.csMethod(), place.stmt(), news);
                }
            }
            for (int i = served; i < start.served; ++i) {
                Place place = start.places.get(i);
                sink.thrown(place.csMethod(), place.stmt(), start.any);
            }
            for (Place place : laterPlaces) {
                sink.thrown(place.csMethod(), place.stmt(), start.later);
            }
        }
        return true;
    }

    /**
     * The {@code <clinit>} of {@code cls} lets out {@code exceptions}, which
     * are new to it.
     */
    void onUncaught(JClass cls, Set<CSObj> exceptions) {
        Start start = starts.get(cls);
        if (start == null) {
            return; // start(JClass) reads them all
        }
        SetEx<CSObj> errors = take(start, exceptions);
        if (!errors.isEmpty() && start.served > 0) {
            start.news.addAll(errors);
            await(start);
        } // else the places get the whole set
    }

    private Start start(JClass cls) {
        Start start = starts.get(cls);
        if (start == null) {
            CSObj wrapper = object(cls, first);
            CSObj missing = object(cls, later);
            solver.addPointsTo(csManager.getInstanceField(missing, cause), wrapper);
            SetEx<CSObj> any = setFactory.get();
            any.add(wrapper);
            any.add(missing);
            SetEx<CSObj> alone = setFactory.get();
            alone.add(missing);
            start = new Start(any, alone, csManager.getInstanceField(wrapper, cause),
                    setFactory.get());
            starts.put(cls, start);
            CSMethodThrowResult result = csManager.getCSMethod(
                    solver.getContextSelector().getEmptyContext(),
                    Objects.requireNonNull(cls.getClinit())).getThrowResult();
            if (result != null) {
                take(start, result.uncaughtSet());
            }
        }
        return start;
    }

    /**
     * Adds what the {@code <clinit>} lets out: an {@code Error} to what the
     * places throw, everything else to the cause of the first error.
     *
     * @return the errors that are new
     */
    private SetEx<CSObj> take(Start start, Set<CSObj> exceptions) {
        SetEx<CSObj> errors = setFactory.get();
        PointsToSet causes = solver.makePointsToSet();
        for (CSObj exception : exceptions) {
            if (!solver.getTypeSystem().isSubtype(error, exception.getObject().getType())) {
                causes.addObject(exception);
            } else if (start.any.add(exception)) {
                errors.add(exception);
            }
        }
        if (!causes.isEmpty()) {
            solver.addPointsTo(start.cause, causes);
        }
        return errors;
    }

    private CSObj object(JClass failed, JClass thrown) {
        Obj obj = solver.getHeapModel().getMockObj(DESCRIPTOR, failed, thrown.getType());
        CSObj csObj = csManager.getCSObj(solver.getContextSelector().getEmptyContext(), obj);
        solver.addPointsTo(csManager.getInstanceField(csObj, message), csManager.getCSObj(
                solver.getContextSelector().getEmptyContext(),
                solver.getHeapModel().getMockObj(MESSAGE, thrown.getType(), string)));
        return csObj;
    }

    /**
     * @return the classes with a {@code <clinit>} that the start of
     * {@code cls} starts
     */
    private Set<JClass> startsWith(JClass cls) {
        Set<JClass> result = startsWith.get(cls);
        if (result == null) {
            result = new LinkedHashSet<>();
            add(cls, result);
            if (!cls.isInterface()) {
                for (JClass each = cls; each != null; each = each.getSuperClass()) {
                    add(each, result);
                    addInterfaces(each, result);
                }
            }
            startsWith.put(cls, result);
        }
        return result;
    }

    private static void add(JClass cls, Set<JClass> result) {
        if (cls.getClinit() != null) {
            result.add(cls);
        }
    }

    private static void addInterfaces(JClass cls, Set<JClass> result) {
        for (JClass iface : cls.getInterfaces()) {
            if (iface != null) { // missing (see JClass#getInterfaces)
                if (iface.getDeclaredMethods().stream()
                        .anyMatch(method -> !method.isAbstract() && !method.isStatic())) {
                    add(iface, result);
                }
                addInterfaces(iface, result);
            }
        }
    }
}
