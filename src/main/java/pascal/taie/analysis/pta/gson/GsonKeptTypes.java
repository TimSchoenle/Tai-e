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

package pascal.taie.analysis.pta.gson;

import org.jspecify.annotations.Nullable;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.Plugin;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.ClassLiteral;
import pascal.taie.ir.exp.Var;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.util.Comparator;
import java.util.List;
import java.util.stream.Collectors;

/**
 * Option {@code gson-kept-types-given}: the result of gson 2.14.0 or 2.15.0's
 * {@code GsonTypes#canonicalize} also holds the Class object of every type
 * of the keep set of option {@code gson-read-closure}.
 * <p>
 * Why: the JDK makes the Class of a type argument from the text of a generic
 * signature ({@code CoreReflectionFactory#makeNamedType}, a
 * {@code Class.forName} on a computed name), which the analysis does not
 * follow. So the element type of a {@code Map<String, Foo>} field never
 * reaches a {@code TypeToken}, and gson never makes a {@code Foo}.
 * <p>
 * Where: every {@code TypeToken} constructor takes its {@code type} from
 * {@code canonicalize} and its {@code rawType} from that type (the bytecode
 * the pins fix). So adapters, constructors, array components, enum constants
 * and the fields gson writes all follow from gson's own bytecode.
 * <p>
 * Sound, no new premise: facts are only added. The keep set holds every
 * class gson makes by reflection or Unsafe (premise S118-P7, the one of
 * {@code gson-read-closure}); a kept type that is only written is given too.
 * When that option stands down its keep set is empty, so nothing is given
 * and the gap stays (logged).
 */
public final class GsonKeptTypes implements Plugin {

    public static final String OPTION = "gson-kept-types-given";

    private static final Logger logger = LoggerFactory.getLogger(GsonKeptTypes.class);

    private static final String CANONICALIZE =
            "<com.google.gson.internal.GsonTypes: java.lang.reflect.Type"
                    + " canonicalize(java.lang.reflect.Type)>";

    private Solver solver;

    /**
     * The method whose result holds the kept types, or null when nothing is
     * given. It is no entry point, so it is never reachable before
     * {@link #onStart()}.
     */
    private @Nullable JMethod canonicalize;

    /**
     * The return variable of {@link #canonicalize} that receives them.
     */
    private @Nullable Var result;

    private List<Obj> classObjs = List.of();

    @Override
    public void setSolver(Solver solver) {
        this.solver = solver;
    }

    @Override
    public void onStart() {
        canonicalize = null;
        result = null;
        classObjs = List.of();
        GsonReadClosure closure = solver.getGsonReadClosure();
        if (closure == null || !closure.isActive()) {
            logger.info("{} gives nothing: gson-read-closure is off or stood down", OPTION);
            return;
        }
        JMethod method = solver.getHierarchy().getMethod(CANONICALIZE);
        if (method == null) {
            logger.info("{} gives nothing: {} is missing", OPTION, CANONICALIZE);
            return;
        }
        Var carrier = carrier(method);
        if (carrier == null) {
            logger.info("{} gives nothing: no return variable of {} holds a Class", OPTION, method);
            return;
        }
        List<Type> types = closure.keepSet().stream()
                .sorted(Comparator.comparing(Type::getName))
                .toList();
        canonicalize = method;
        result = carrier;
        classObjs = types.stream()
                .map(t -> solver.getHeapModel().getConstantObj(ClassLiteral.get(t)))
                .toList();
        logger.info("{}: {} types: {}", OPTION, types.size(),
                types.stream().map(Type::getName).collect(Collectors.joining(" ")));
    }

    /**
     * One return variable is enough, as each flows to every caller. The
     * variables of gson's own {@code Type} implementations are left out: a
     * Class object there would be the receiver of their constructors. The
     * parameter is the last choice, as it is also read inside the method.
     *
     * @return the return variable whose type a Class object has, or null
     */
    private @Nullable Var carrier(JMethod method) {
        TypeSystem typeSystem = solver.getTypeSystem();
        Type classType = typeSystem.getClassType(ClassNames.CLASS);
        IR ir = method.getIR();
        return ir.getReturnVars().stream()
                .filter(v -> typeSystem.isSubtype(v.getType(), classType))
                .min(Comparator.comparing(ir::isParam).thenComparing(Var::getIndex))
                .orElse(null);
    }

    @Override
    public void onNewCSMethod(CSMethod csMethod) {
        if (result == null || csMethod.getMethod() != canonicalize) {
            return;
        }
        PointsToSet given = solver.makePointsToSet();
        for (Obj classObj : classObjs) {
            given.addObject(solver.getCSManager().getCSObj(
                    solver.getContextSelector().getEmptyContext(), classObj));
        }
        solver.addVarPointsTo(csMethod.getContext(), result, given);
    }
}
