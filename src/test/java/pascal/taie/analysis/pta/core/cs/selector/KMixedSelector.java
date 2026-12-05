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

package pascal.taie.analysis.pta.core.cs.selector;

import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.language.classes.JMethod;

import java.util.IdentityHashMap;
import java.util.Map;

/**
 * Contexts by the callee (option {@code cs:k-mixed}): the receiver object for
 * the methods named {@code n} and those of a class {@code R}, the call site
 * for the others named {@code k}, and the empty context for all others, so
 * that one target may have callees of both sorts. While {@link #callSiteFree}
 * is set, the methods named {@code k} get the empty context instead, and the
 * selector reports its instance contexts call-site free. Each callee is
 * classified at its first selection or question and kept in an identity map,
 * so that the first of them draws the callee's identity hash code. Counts the
 * instance selections of the receiver-dependent and of the other callees.
 */
public class KMixedSelector extends KLimitingSelector<Object> {

    /**
     * The instance selections of receiver-dependent callees.
     */
    public static long dependentSelections;

    /**
     * The instance selections of the other callees.
     */
    public static long freeSelections;

    /**
     * Whether every callee is reported free, also a dependent one: breaks
     * the contract of {@link #isInstanceContextReceiverFree}.
     */
    public static boolean lying;

    /**
     * The value of {@link #isInstanceContextCallSiteFree()} of the selectors
     * created after it is set.
     */
    public static boolean callSiteFree;

    private final boolean free = callSiteFree;

    private enum Kind {
        EMPTY, RECEIVER, CALL_SITE
    }

    private final Map<JMethod, Kind> kinds = new IdentityHashMap<>();

    public KMixedSelector(int k, int hk) {
        super(k, hk);
    }

    private Kind kindOf(JMethod callee) {
        Kind kind = kinds.get(callee);
        if (kind == null) {
            if (callee.getDeclaringClass().getName().equals("R")) {
                kind = Kind.RECEIVER;
            } else {
                kind = switch (callee.getName()) {
                    case "n" -> Kind.RECEIVER;
                    case "k" -> free ? Kind.EMPTY : Kind.CALL_SITE;
                    default -> Kind.EMPTY;
                };
            }
            kinds.put(callee, kind);
        }
        return kind;
    }

    @Override
    public Context selectContext(CSCallSite callSite, JMethod callee) {
        return getEmptyContext();
    }

    @Override
    public Context selectContext(CSCallSite callSite, CSObj recv, JMethod callee) {
        Kind kind = kindOf(callee);
        if (kind == Kind.RECEIVER) {
            ++dependentSelections;
        } else {
            ++freeSelections;
        }
        return switch (kind) {
            case RECEIVER -> factory.append(recv.getContext(), recv.getObject(), limit);
            case CALL_SITE -> factory.append(
                    callSite.getContext(), callSite.getCallSite(), limit);
            case EMPTY -> getEmptyContext();
        };
    }

    @Override
    public boolean isInstanceContextCallSiteFree() {
        return free;
    }

    @Override
    public boolean isInstanceContextReceiverFree(CSCallSite callSite, JMethod callee) {
        return kindOf(callee) != Kind.RECEIVER || lying;
    }
}
