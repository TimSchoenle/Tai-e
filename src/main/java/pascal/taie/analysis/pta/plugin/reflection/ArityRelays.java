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

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.cs.element.MockPointer;
import pascal.taie.analysis.pta.core.cs.element.RelayDescriptor;
import pascal.taie.analysis.pta.core.solver.PointerFlowEdge;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.LeftOut;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.IntLiteral;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.New;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.Map;
import java.util.Set;

import static pascal.taie.analysis.graph.flowgraph.FlowKind.PARAMETER_PASSING;

/**
 * The argument relays of option {@code reflection-args-arity}: the elements
 * of an argument array whose length the analysis knows reach only the
 * parameters of reflective callees with that many parameters.
 * <p>
 * {@code Method.invoke} and {@code Constructor.newInstance} throw
 * {@code IllegalArgumentException} before the callee runs when the length
 * of the argument array (0 for {@code null}) differs from the callee's
 * parameter count (their specification; JDK 25
 * {@code DirectMethodHandleAccessor.checkArgumentCount} and
 * {@code DirectConstructorHandleAccessor.newInstance} compare
 * {@code arraylength} with {@code paramCount}). An array object
 * allocated by {@code new T[c]} with a constant {@code c} has length
 * {@code c} for its whole life, so its elements never become the arguments
 * of a callee with another parameter count. The length of every other array
 * object (made by reflection, by native code, of a non-constant length) is
 * unknown, and its elements reach every callee, as without the option.
 * <p>
 * Per argument variable (in a context) one relay takes the elements of the
 * arrays of unknown length and passes them to every reflective callee's
 * reference parameters; one relay per parameter count {@code n} takes the
 * elements of the arrays of length {@code n} and passes them to the
 * reference parameters of the callees with {@code n} parameters. Each
 * parameter edge keeps the parameter type's filter.
 */
final class ArityRelays {

    /**
     * Descriptor of the relay of the arrays of unknown length.
     */
    private static final RelayDescriptor UNKNOWN_DESC = () -> "ReflectiveArgsRelay";

    /**
     * Descriptor of the relay of the arrays of one known length.
     */
    private static final RelayDescriptor LENGTH_DESC = () -> "ReflectiveArgsLengthRelay";

    /**
     * Marks an array object whose length the analysis does not know.
     */
    static final int UNKNOWN = -1;

    /**
     * The key of the relay of the arrays of length {@code length} that
     * {@code args} points to.
     */
    private record LengthKey(CSVar args, int length) {
    }

    private final Solver solver;

    private final CSManager csManager;

    private final Type objectType;

    private final Map<CSVar, MockPointer> unknownRelays = Maps.newMap();

    private final Map<CSVar, Map<Integer, MockPointer>> lengthRelays = Maps.newMap();

    /** By call the argument variables it passed to a callee, for {@link #tell}. */
    private final Map<Invoke, Set<CSVar>> passed = Maps.newLinkedHashMap();

    ArityRelays(Solver solver) {
        this.solver = solver;
        this.csManager = solver.getCSManager();
        this.objectType = solver.getTypeSystem().getClassType(ClassNames.OBJECT);
    }

    /**
     * Passes the elements of the arrays {@code csArgs} points to into the
     * reference parameters of {@code callee} in {@code calleeCtx}: those of
     * the arrays of unknown length and of the arrays of length
     * {@code callee.getParamCount()}.
     */
    void pass(Invoke call, CSVar csArgs, Context calleeCtx,
              JMethod callee) {
        if (callee.getIR().getParams().stream()
                .noneMatch(p -> ReflectiveActionModel.isConcerned(p.getType()))) {
            return;
        }
        passed.computeIfAbsent(call, c -> Sets.newSet()).add(csArgs);
        MockPointer unknown = unknownRelay(csArgs);
        MockPointer known = lengthRelay(csArgs, callee.getParamCount());
        for (Var param : callee.getIR().getParams()) {
            Type type = param.getType();
            if (ReflectiveActionModel.isConcerned(type)) {
                CSVar csParam = csManager.getCSVar(calleeCtx, param);
                solver.addPFGEdge(new PointerFlowEdge(PARAMETER_PASSING, unknown, csParam), type);
                solver.addPFGEdge(new PointerFlowEdge(PARAMETER_PASSING, known, csParam), type);
            }
        }
    }

    /**
     * Connects the arrays that {@code csVar} newly points to with the relays
     * of {@code csVar} that take them.
     */
    void onNewPointsToSet(CSVar csVar, PointsToSet pts) {
        MockPointer unknown = unknownRelays.get(csVar);
        Map<Integer, MockPointer> byLength = lengthRelays.get(csVar);
        if (unknown == null && byLength == null) {
            return;
        }
        pts.forEach(array -> {
            int length = lengthOf(array);
            MockPointer relay = length == UNKNOWN ? unknown
                    : byLength == null ? null : byLength.get(length);
            if (relay != null) {
                connect(array, relay);
            }
        });
    }

    /**
     * Tells {@code leftOut} which arrays the finished analysis keeps from
     * which callees of a call, by the length and the parameter count.
     */
    void tell(LeftOut leftOut) {
        passed.forEach((call, variables) -> variables.forEach(csArgs ->
                solver.getPointsToSetOf(csArgs).forEach(array -> {
                    int length = lengthOf(array);
                    if (length > 0) {
                        lengthRelays.get(csArgs).keySet().stream()
                                .filter(count -> count != length)
                                .forEach(count -> leftOut.add("reflection-args-arity", call,
                                        "arrays of length " + length
                                                + " for callees with " + count + " parameters"));
                    }
                })));
    }

    private MockPointer unknownRelay(CSVar csArgs) {
        MockPointer relay = unknownRelays.get(csArgs);
        if (relay == null) {
            relay = csManager.getMockPointer(UNKNOWN_DESC, csArgs, objectType);
            unknownRelays.put(csArgs, relay);
            connectExisting(csArgs, UNKNOWN, relay);
        }
        return relay;
    }

    private MockPointer lengthRelay(CSVar csArgs, int length) {
        Map<Integer, MockPointer> byLength = lengthRelays.computeIfAbsent(csArgs, k -> Maps.newMap());
        MockPointer relay = byLength.get(length);
        if (relay == null) {
            relay = csManager.getMockPointer(LENGTH_DESC, new LengthKey(csArgs, length), objectType);
            byLength.put(length, relay);
            connectExisting(csArgs, length, relay);
        }
        return relay;
    }

    /**
     * Connects the arrays of length {@code length} ({@link #UNKNOWN} for
     * unknown) that {@code csArgs} points to now with {@code relay}.
     */
    private void connectExisting(CSVar csArgs, int length, MockPointer relay) {
        solver.getPointsToSetOf(csArgs).forEach(array -> {
            if (lengthOf(array) == length) {
                connect(array, relay);
            }
        });
    }

    private void connect(CSObj array, MockPointer relay) {
        solver.addPFGEdge(csManager.getArrayIndex(array), relay, PARAMETER_PASSING);
    }

    /**
     * @return the length of array object {@code array}: the constant length
     * of its allocation {@code new T[c]}, else {@link #UNKNOWN}
     */
    static int lengthOf(CSObj array) {
        if (array.getObject().getAllocation() instanceof New stmt
                && stmt.getRValue() instanceof NewArray newArray
                && newArray.getLength().isConst()
                && newArray.getLength().getConstValue() instanceof IntLiteral literal
                && literal.getValue() >= 0) {
            return literal.getValue();
        }
        return UNKNOWN;
    }
}
