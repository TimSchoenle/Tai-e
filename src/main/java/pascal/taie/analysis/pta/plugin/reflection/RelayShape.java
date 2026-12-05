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
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import java.util.Set;

/**
 * What a relay reader found: the one {@code Method.invoke} of the relay and
 * the methods it may call, or why the bytecode does not have the shape.
 *
 * @param relay         the name of the relay, for the log
 * @param site          the call, {@code null} on a mismatch
 * @param targets       the methods the call may call, empty on a mismatch
 * @param holder        the class whose objects the shape needs to come only
 *                      from {@code constructions} ({@link HeldTargets} stops
 *                      the relay when the analysis sees one come otherwise),
 *                      or {@code null}
 * @param holderThis    {@code this} of the method of {@code holder} on the
 *                      relay's path, {@code null} without a holder
 * @param constructions the calls of constructors of {@code holder} that the
 *                      reader read, empty without a holder
 * @param holderField   the field of {@code holder} whose Method the call
 *                      calls, or {@code null} when the Methods do not come
 *                      from a field of the holder (or without a holder)
 * @param mismatch      why the shape does not match, {@code null} when it does
 */
record RelayShape(String relay, @Nullable Invoke site, Set<JMethod> targets,
                  @Nullable JClass holder, @Nullable Var holderThis,
                  Set<Invoke> constructions, @Nullable JField holderField,
                  @Nullable String mismatch) {

    static RelayShape mismatch(String relay, String reason) {
        return new RelayShape(relay, null, Set.of(), null, null, Set.of(), null, reason);
    }

    static RelayShape match(String relay, Invoke site, Set<JMethod> targets) {
        return new RelayShape(relay, site, Set.copyOf(targets), null, null, Set.of(), null, null);
    }

    /**
     * A match whose premise holds only for objects of {@code holder} that
     * the {@code constructions} the reader read made; {@code holderField}
     * as for the record, {@code null} when the Methods come from elsewhere.
     */
    static RelayShape guarded(String relay, Invoke site, Set<JMethod> targets,
                              JClass holder, Var holderThis, Set<Invoke> constructions,
                              @Nullable JField holderField) {
        return new RelayShape(relay, site, Set.copyOf(targets), holder, holderThis,
                Set.copyOf(constructions), holderField, null);
    }
}
