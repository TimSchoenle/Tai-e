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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.Descriptor;
import pascal.taie.analysis.pta.core.heap.MergedArrayObjs;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.plugin.exception.ExceptionAnalysis;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.IRBuildHelper;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.Subsignature;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;

/**
 * Option {@code clone-checks-cloneable}: {@code Object.clone()} gives back
 * only what can be cloned. For an object whose class does not implement
 * {@code Cloneable} it throws a {@code CloneNotSupportedException} (JLS
 * 10.7 and the API of {@code Object}); the native model alone returns every
 * receiver.
 * <ul>
 * <li>A call statement with option {@code copies-per-call-site} decides per
 * receiver: the refused ones do not reach its result, and the call throws the
 * exception.</li>
 * <li>Every other call gets the return of the body, whose copy is a cast to
 * {@code Cloneable} here. A call that is no statement (reflection, a method
 * handle) throws the exception whatever its receivers are.</li>
 * </ul>
 * An object passes when its type is a subtype of {@code Cloneable}, as every
 * array is, or when it does not name the class of the run: it is not
 * functional, or its type is an interface, an abstract or a phantom class.
 * What passes for this reason alone stands in the result as a
 * {@link Decisions.Decision} {@code class not known: <type>}.
 */
public final class CloneChecks implements Plugin {

    public static final String OPTION = "clone-checks-cloneable";

    private static final Logger logger = LogManager.getLogger(CloneChecks.class);

    private static final Descriptor EXCEPTION = () -> "CloneNotSupportedObj";

    private static final Descriptor MESSAGE = () -> "CloneNotSupportedMessageObj";

    private static final Subsignature MESSAGE_INIT =
            Subsignature.get("void <init>(java.lang.String)");

    private final Solver solver;

    private final CSManager csManager;

    private final TypeSystem typeSystem;

    private final ExceptionAnalysis exceptions;

    private final JMethod clone;

    private final Type cloneable;

    private final Var receiver;

    private final Var returned;

    private @Nullable CSObj exception;

    /**
     * The call statements that a receiver was refused at.
     */
    private final Set<CSCallSite> refusing = Sets.newSet();

    /**
     * Those of {@link #refusing} that do not throw the exception yet.
     */
    private List<CSCallSite> waiting = new ArrayList<>();

    private final Set<Type> unknown = new LinkedHashSet<>();

    private CloneChecks(Solver solver, ExceptionAnalysis exceptions, JMethod clone) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.typeSystem = solver.getTypeSystem();
        this.exceptions = exceptions;
        this.clone = clone;
        this.cloneable = typeSystem.getClassType("java.lang.Cloneable");
        IRBuildHelper helper = new IRBuildHelper(clone);
        this.receiver = helper.getThisVar();
        this.returned = helper.getReturnVar();
        clone.replaceNativeIR(helper.build(new ArrayList<>(List.of(
                new Cast(returned, new CastExp(receiver, cloneable)),
                helper.newReturn()))));
    }

    /**
     * @return the plugin, which {@code solver} asks from now on, or
     * {@code null} when the option is off
     * @throws ConfigException without option {@code copies-per-call-site}
     */
    public static @Nullable CloneChecks install(DefaultSolver solver, ExceptionAnalysis exceptions) {
        if (!solver.getOptions().getBoolean(OPTION)) {
            return null;
        }
        JMethod clone = solver.getPerSiteClone();
        if (clone == null) {
            throw new ConfigException(OPTION + " needs " + DefaultSolver.COPIES_PER_CALL_SITE);
        }
        CloneChecks checks = new CloneChecks(solver, exceptions, clone);
        solver.setCloneChecks(checks);
        return checks;
    }

    /**
     * Notes that {@code site} throws when {@code object} is refused.
     *
     * @return whether a clone of {@code object} may be made at {@code site}
     */
    boolean admits(CSCallSite site, Obj object) {
        if (MergedArrayObjs.isSubtype(typeSystem, cloneable, object)) {
            return true;
        }
        if (!namesItsClass(object)) {
            unknown.add(object.getType());
            return true;
        }
        if (refusing.add(site)) {
            waiting.add(site);
        }
        return false;
    }

    private static boolean namesItsClass(Obj object) {
        if (!object.isFunctional() || !(object.getType() instanceof ClassType type)) {
            return false;
        }
        JClass cls = type.getJClass();
        return cls != null && !cls.isPhantom() && !cls.isInterface() && !cls.isAbstract();
    }

    /**
     * The cast in the body holds back what does not name its class.
     */
    @Override
    public void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        if (csVar.getVar() != receiver) {
            return;
        }
        PointsToSet passing = solver.makePointsToSet();
        for (CSObj object : pts) {
            Obj obj = object.getObject();
            if (!MergedArrayObjs.isSubtype(typeSystem, cloneable, obj) && !namesItsClass(obj)) {
                unknown.add(obj.getType());
                passing.addObject(object);
            }
        }
        if (!passing.isEmpty()) {
            solver.addPointsTo(csManager.getCSVar(csVar.getContext(), returned), passing);
        }
    }

    @Override
    public void onNewCallEdge(Edge<CSCallSite, CSMethod> edge) {
        // an edge of another kind stands for no call statement of a receiver
        if (edge.getKind() == CallKind.OTHER && edge.getCallee().getMethod() == clone) {
            exceptions.throwsBesides(edge, exception());
        }
    }

    @Override
    public void onWorkListEmpty() {
        List<CSCallSite> now = waiting;
        waiting = new ArrayList<>();
        if (!now.isEmpty()) {
            exceptions.throwAt(now, exception());
        }
    }

    /**
     * @return the one exception of all calls; like the errors of a class
     * start it has a message of unknown value and no other content
     */
    private CSObj exception() {
        if (exception == null) {
            JClass thrown = jreClass("java.lang.CloneNotSupportedException");
            JField message = messageField();
            var context = solver.getContextSelector().getEmptyContext();
            exception = csManager.getCSObj(context, solver.getHeapModel()
                    .getMockObj(EXCEPTION, clone, thrown.getType(), clone));
            solver.addPointsTo(csManager.getInstanceField(exception, message),
                    csManager.getCSObj(context, solver.getHeapModel()
                            .getMockObj(MESSAGE, clone, jreClass("java.lang.String").getType(), clone)));
        }
        return exception;
    }

    private JField messageField() {
        return ExceptionAnalysis.messageField(Objects.requireNonNull(
                jreClass("java.lang.Throwable").getDeclaredMethod(MESSAGE_INIT)));
    }

    private JClass jreClass(String name) {
        return Objects.requireNonNull(solver.getHierarchy().getJREClass(name), name);
    }

    @Override
    public void onFinish() {
        Decisions.add(solver.getResult(), OPTION, unknown.stream()
                .map(type -> new Decisions.Decision(OPTION, null, null, "class not known: " + type))
                .toList());
        logger.info("{}: {} call sites refuse a receiver, {} types of an unknown class pass",
                OPTION, refusing.size(), unknown.size());
    }
}
