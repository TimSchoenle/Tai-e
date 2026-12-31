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

import org.apache.logging.log4j.LogManager;
import org.apache.logging.log4j.Logger;
import org.jspecify.annotations.Nullable;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.ArrayList;
import java.util.List;

/**
 * The targets of the {@code Method.invoke} of four relays (option
 * {@code reflection-relay-targets}): {@link JoptRelay}, {@link JnaRelay},
 * {@link GuavaRelay} and {@link MethodUtilRelay}. Each relay whose bytecode
 * has the shape its reader checks calls only the methods the reader gives;
 * a relay of another shape is off and says why in one log line.
 * <p>
 * Each matching relay is a {@link HeldTargets.Rule}: at its call, a target
 * outside the relay's methods is held back, never a receiver. The premise of
 * a relay holds in every context ({@link HeldTargets.Rule#holdsIn} is always true), so a
 * context of the call gets its held targets back only when it has met no
 * method of the relay. A relay with a holder class
 * ({@link RelayShape#holder()}) stops for good when the analysis sees an
 * object of the holder come otherwise than by the constructor calls its
 * reader read ({@link HeldTargets}; with option
 * {@code reflection-relay-local-stops}, a relay whose Method comes from a
 * field of the holder gives back only what such objects carry there). A holder that is {@code Serializable}
 * does not match at all (its reader says so).
 */
final class RelayTargets {

    private static final Logger logger = LogManager.getLogger(RelayTargets.class);

    private RelayTargets() {
    }

    /**
     * The rule of one relay whose shape matches.
     */
    private record Rule(RelayShape shape, Invoke site, HeldTargets.@Nullable Holder holder)
            implements HeldTargets.Rule {

        @Override
        public boolean admits(JMethod target) {
            return shape.targets().contains(target);
        }

        @Override
        public boolean holdsIn(Context context, Solver solver) {
            return true;
        }

        @Override
        public String name() {
            return shape.relay();
        }

        @Override
        public String option() {
            return "reflection-relay-targets";
        }
    }

    /**
     * @return the rules of the relays whose shape matches, empty when none
     * does (each logged)
     */
    static List<HeldTargets.Rule> of(ClassHierarchy hierarchy) {
        return of(List.of(JoptRelay.read(hierarchy), JnaRelay.read(hierarchy),
                GuavaRelay.read(hierarchy), MethodUtilRelay.read(hierarchy)));
    }

    /**
     * @return the rules of the {@code shapes} that match, empty when none
     * does (each logged)
     */
    static List<HeldTargets.Rule> of(List<RelayShape> shapes) {
        List<HeldTargets.Rule> rules = new ArrayList<>();
        for (RelayShape shape : shapes) {
            Invoke site = shape.site();
            if (shape.mismatch() != null || site == null) {
                logger.info("Reflection relay targets: {} off, {}", shape.relay(), shape.mismatch());
                continue;
            }
            logger.info("Reflection relay targets: {} on, {} takes {} methods",
                    shape.relay(), site, shape.targets().size());
            JClass holder = shape.holder();
            Var self = shape.holderThis();
            HeldTargets.@Nullable Holder guard = holder == null || self == null ? null
                    : new HeldTargets.Holder(holder, self, shape.constructions(), shape.holderField());
            rules.add(new Rule(shape, site, guard));
        }
        return List.copyOf(rules);
    }
}
