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

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.IR;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.JumpStmt;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.SwitchStmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.AnalysisException;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collection;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * The option {@code array-self-stores}: a store {@code b[j] = v} whose
 * value was read from the same array that it writes is left out.
 * <p>
 * The store is a self store when its base and the array of the load that
 * defines its value lead to one variable {@code r} of the method through
 * variables that each have exactly one definition, a copy or a cast (the
 * value's chain ends at the load), and {@code r} holds one array during an
 * invocation: a parameter or {@code this} that the method never assigns, or
 * a variable with one definition in the IR that no jump or exception
 * handler of the method leads back to. Then each run of the store writes
 * into the array {@code R} that {@code r} holds an element read from
 * {@code R}, so the store adds no element to {@code R}; what the store
 * edges would add to the other arrays of the base's set comes only from
 * merging, never from a run. Statements the analysis adds to the method
 * (the arraycopy model, for one) count as definitions too.
 * <p>
 * Which stores are self stores depends on the definitions only, so it is
 * decided once per store. A statement added later that defines a variable
 * a decided store relies on ends the run ({@link #checkAdded}).
 */
final class ArraySelfStores {

    /** The longest copy or cast chain followed. */
    private static final int MAX_CHAIN = 64;

    /** Per store asked for: whether it is a self store. */
    private final Map<StoreArray, Boolean> decided = new IdentityHashMap<>();

    /** The variables whose definitions a self store relies on. */
    private final Set<Var> reliedOn = Sets.newSet();

    /** Per method: the statements added to it besides its IR. */
    private final Map<JMethod, Set<Stmt>> added = Maps.newMap();

    /**
     * @return whether {@code store} is a self store, left out
     */
    boolean skips(StoreArray store) {
        Boolean self = decided.get(store);
        if (self == null) {
            self = decide(store);
            decided.put(store, self);
        }
        return self;
    }

    /**
     * Records statements added to {@code method} besides its IR.
     *
     * @throws AnalysisException if one defines a variable that a self
     *                           store relies on
     */
    void checkAdded(JMethod method, Collection<Stmt> stmts) {
        IR ir = method.getIR();
        for (Stmt stmt : stmts) {
            if (isInIR(ir, stmt)) {
                // the IR itself, which the solver also adds by this path
                continue;
            }
            if (added.computeIfAbsent(method, m -> Sets.newSet()).add(stmt)
                    && stmt.getDef().orElse(null) instanceof Var var
                    && reliedOn.contains(var)) {
                throw new AnalysisException("array-self-stores: an added statement defines "
                        + var + " of " + method + ", on which a left-out store relies: "
                        + stmt);
            }
        }
    }

    /**
     * @return whether {@code stmt} is a statement of {@code ir} (added ones
     * are not)
     */
    private static boolean isInIR(IR ir, Stmt stmt) {
        int index = stmt.getIndex();
        return index >= 0 && index < ir.getStmts().size() && ir.getStmt(index) == stmt;
    }

    private boolean decide(StoreArray store) {
        Var base = store.getArrayAccess().getBase();
        JMethod method = base.getMethod();
        Definitions defs = new Definitions(method, added.get(method));
        List<Var> chain = new ArrayList<>();
        Var root = defs.root(base, chain);
        if (root == null || !defs.holdsOneArray(root)) {
            return false;
        }
        Var value = store.getRValue();
        for (int step = 0; step < MAX_CHAIN; ++step) {
            chain.add(value);
            Stmt def = defs.single(value);
            if (def instanceof Copy copy) {
                value = copy.getRValue();
            } else if (def instanceof Cast cast) {
                value = cast.getRValue().getValue();
            } else if (def instanceof LoadArray load
                    && defs.root(load.getArrayAccess().getBase(), chain) == root) {
                reliedOn.addAll(chain);
                reliedOn.add(root);
                return true;
            } else {
                return false;
            }
        }
        return false;
    }

    /** The definitions of the variables of one method, IR and added statements. */
    private static final class Definitions {

        private final IR ir;

        /** Per variable: its definitions. */
        private final Map<Var, Integer> counts = Maps.newMap();

        /** Per variable with one definition: that statement. */
        private final Map<Var, Stmt> first = Maps.newMap();

        /** The least index of a jump target or exception handler, else MAX_VALUE. */
        private final int leastTarget;

        Definitions(JMethod method, @Nullable Set<Stmt> addedStmts) {
            ir = method.getIR();
            int least = Integer.MAX_VALUE;
            for (Stmt stmt : ir) {
                count(stmt);
                if (stmt instanceof JumpStmt jump) {
                    for (Stmt target : jump.getTargets()) {
                        least = Math.min(least, target.getIndex());
                    }
                    if (stmt instanceof SwitchStmt sw) {
                        least = Math.min(least, sw.getDefaultTarget().getIndex());
                    }
                }
            }
            for (ExceptionEntry entry : ir.getExceptionEntries()) {
                least = Math.min(least, entry.handler().getIndex());
            }
            leastTarget = least;
            if (addedStmts != null) {
                addedStmts.forEach(this::count);
            }
        }

        private void count(Stmt stmt) {
            if (stmt.getDef().orElse(null) instanceof Var var) {
                counts.merge(var, 1, Integer::sum);
                first.putIfAbsent(var, stmt);
            }
        }

        /**
         * @return the definition of {@code var} if it has exactly one, else
         * null; a parameter and {@code this} have their argument besides
         * any definition in the body
         */
        @Nullable Stmt single(Var var) {
            return !ir.isThisOrParam(var) && counts.getOrDefault(var, 0) == 1
                    ? first.get(var) : null;
        }

        /**
         * @return the variable that {@code var} leads to through copies and
         * casts, each its variable's one definition, each passed variable
         * added to {@code chain}; null if the chain is longer than
         * {@link #MAX_CHAIN}
         */
        @Nullable Var root(Var var, List<Var> chain) {
            Var at = var;
            for (int step = 0; step < MAX_CHAIN; ++step) {
                Stmt def = single(at);
                if (def instanceof Copy copy) {
                    chain.add(at);
                    at = copy.getRValue();
                } else if (def instanceof Cast cast) {
                    chain.add(at);
                    at = cast.getRValue().getValue();
                } else {
                    return at;
                }
            }
            return null;
        }

        /**
         * @return whether {@code var} holds one array during an invocation
         */
        boolean holdsOneArray(Var var) {
            int count = counts.getOrDefault(var, 0);
            if (ir.isThisOrParam(var)) {
                return count == 0;
            }
            if (count != 1) {
                return false;
            }
            Stmt def = first.get(var);
            return isInIR(ir, def) && leastTarget > def.getIndex();
        }
    }
}
