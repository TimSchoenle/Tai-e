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
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

/**
 * The exact parameter types that calls of {@code Class.getMethod},
 * {@code getDeclaredMethod}, {@code getConstructor} and
 * {@code getDeclaredConstructor} ask for (option
 * {@code reflection-exact-params}), where {@link ArgumentSlots} proves what
 * the Class array holds. By their specification these calls return a member
 * only if its parameter types are the class objects of the array, so of the
 * same names. Names are compared: equal names of other class loaders only
 * keep a member that the call does not return. Return types are not compared.
 * <p>
 * Premise of the option: no code of the client or its libraries overwrites
 * the private fields of the classes of java.base (the parameter types a
 * {@code Method} or {@code Constructor} holds).
 */
final class ExactParameters {

    static final String KIND = "lookup-refused";

    private final @Nullable EmptyArrays emptyArrays;

    /**
     * The names of the parameter types of each call asked; empty when they
     * are not known.
     */
    private final Map<Invoke, Optional<List<String>>> paramTypes = Maps.newMap();

    private long refused;

    /**
     * The members each call was refused.
     */
    private final Map<Invoke, Set<JMethod>> refusedMembers = Maps.newMap();

    /**
     * @param emptyArrays the fields that hold an array without elements, or
     *                    {@code null} when they are not looked at
     */
    ExactParameters(@Nullable EmptyArrays emptyArrays) {
        this.emptyArrays = emptyArrays;
    }

    /**
     * @return whether {@code call} may return {@code member}
     */
    boolean mayReturn(Invoke call, JMethod member) {
        Optional<List<String>> asked = paramTypes.computeIfAbsent(call, this::paramTypes);
        if (asked.isEmpty() || asked.get().equals(
                member.getParamTypes().stream().map(Type::getName).toList())) {
            return true;
        }
        ++refused;
        refusedMembers.computeIfAbsent(call, c -> Sets.newLinkedSet()).add(member);
        return false;
    }

    /**
     * @return how often a member was refused, over all contexts of the calls
     */
    long refused() {
        return refused;
    }

    /**
     * @return the members refused, each once per call
     */
    List<Decisions.Decision> decisions() {
        List<Decisions.Decision> decisions = new ArrayList<>();
        refusedMembers.forEach((call, members) -> members.forEach(member -> decisions.add(
                new Decisions.Decision(KIND, call, null, member.toString()))));
        return decisions;
    }

    private Optional<List<String>> paramTypes(Invoke call) {
        Var array = call.getInvokeExp().getArg(call.getInvokeExp().getArgCount() - 1);
        if (emptyArrays != null && emptyArrays.isEmptyArray(call, array)) {
            return Optional.of(List.of());
        }
        return Optional.ofNullable(ArgumentSlots.classNames(call, array));
    }
}
