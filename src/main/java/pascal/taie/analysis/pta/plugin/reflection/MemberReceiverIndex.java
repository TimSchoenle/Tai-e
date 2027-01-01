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
import pascal.taie.language.classes.JClass;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.InsertionOrderSet;
import pascal.taie.util.collection.Maps;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

/**
 * Pairs the instance members (the targets of {@code Method.invoke}, the
 * fields of {@code Field.get} and {@code Field.set}) and the receiver
 * objects of one reflective call site in one context, as both sets grow.
 * <p>
 * The JVM accepts a receiver for an instance member of class {@code C} only
 * when it is an instance of {@code C} (else {@code IllegalArgumentException}),
 * so only such pairs are visited. Members are kept by declaring class,
 * receivers by type, and receiver types by each class in their
 * {@link SupertypeClosure}. A new receiver visits only the members declared
 * in a supertype of its type; a new member visits only the receiver types
 * that are subtypes of its declaring class. Each (member, receiver) pair is
 * thus visited once, when the later of the two arrives, and the work of an
 * add is the number of objects given, the supertype closures of their
 * types, and the pairs it creates: linear in the delta, never the product
 * of both full sets.
 * <p>
 * A pair is visited by type: {@link PairAction#apply} gets the member, one
 * receiver type and the receivers of that type that are new to the pair.
 * An action may add to this index (a reflective call edge can open an
 * encapsulated member, and the calls that waited for it add their target
 * here): such a nested add is not run inside the visit, which iterates the
 * sets it would change, but deferred, with a copy of its receivers, and run
 * in call order after the outermost add has made its own visits, before
 * that add returns. The adds thus run one after the other, each against the
 * state the earlier ones left, so every pair is still visited exactly once.
 * An add that no action re-enters runs as before and allocates nothing for
 * this. After an action has thrown, the index is undefined.
 * <p>
 * Members and receivers are kept in insertion order, so that the order of
 * the visits, which decides the
 * targets kept under {@code ReflectionAnalysis.ignoreImpreciseTarget},
 * does not depend on identity hash codes.
 * <p>
 * Within one handler call, add the new receivers before the new members:
 * the new receivers then meet the old members, and the new members meet
 * all receivers, so every new pair is visited exactly once.
 *
 * @param <M> the type of the members
 * @param <R> the type of the receivers
 */
final class MemberReceiverIndex<M, R> {

    /**
     * Handles new (member, receiver) pairs, by receiver type.
     */
    @FunctionalInterface
    interface PairAction<M, R> {

        /**
         * @param member       a member declared in a supertype of {@code receiverType}
         * @param receiverType the type of every receiver in {@code receivers}
         * @param receivers    the receivers not paired with {@code member} before
         */
        void apply(M member, Type receiverType, Collection<R> receivers);
    }

    private final SupertypeClosure supertypes;

    private final Function<? super M, JClass> declaringClassOf;

    private final Function<? super R, Type> typeOf;

    private final Map<JClass, Set<M>> membersByClass = Maps.newHybridMap();

    private final Map<Type, Set<R>> receiversByType = Maps.newHybridMap();

    /**
     * The receiver types present, by each class of their supertype closure.
     */
    private final Map<JClass, List<Type>> typesBySupertype = Maps.newHybridMap();

    /**
     * Objects given, supertype closure entries walked and (member, receiver
     * type) visits, so that a test can check that the work is linear in the
     * delta. Kept in production on purpose: one increment beside a map
     * probe per unit.
     */
    private long work;

    /** Whether an add of this index is running (its visits included). */
    private boolean adding;

    /**
     * The adds that actions made while {@link #adding}, in call order;
     * created by the first such add.
     */
    private @Nullable ArrayDeque<DeferredAdd<M, R>> deferred;

    /**
     * An add made by an action: a member, or else a copy of the receivers.
     */
    private record DeferredAdd<M, R>(@Nullable M member, @Nullable List<R> receivers,
                                     PairAction<M, R> action) {
    }

    MemberReceiverIndex(SupertypeClosure supertypes,
                        Function<? super M, JClass> declaringClassOf,
                        Function<? super R, Type> typeOf) {
        this.supertypes = supertypes;
        this.declaringClassOf = declaringClassOf;
        this.typeOf = typeOf;
    }

    /**
     * Adds receivers and visits each new one with every known member that
     * is declared in a supertype of the receiver's type. Receivers already
     * present are skipped. Called by an action of this index, it is
     * deferred (see the class comment).
     */
    void addReceivers(Iterable<R> receivers, PairAction<M, R> action) {
        if (receivers instanceof Collection<?> collection && collection.isEmpty()) {
            return;
        }
        if (adding) {
            List<R> copy = new ArrayList<>();
            receivers.forEach(copy::add);
            defer(new DeferredAdd<>(null, copy, action));
            return;
        }
        adding = true;
        try {
            visitReceivers(receivers, action);
            runDeferred();
        } finally {
            adding = false;
        }
    }

    /**
     * Adds a member and, if it is new, visits it with every known receiver
     * whose type is a subtype of the member's declaring class. Called by an
     * action of this index, it is deferred (see the class comment).
     */
    void addMember(M member, PairAction<M, R> action) {
        if (adding) {
            defer(new DeferredAdd<>(member, null, action));
            return;
        }
        adding = true;
        try {
            visitMember(member, action);
            runDeferred();
        } finally {
            adding = false;
        }
    }

    private void defer(DeferredAdd<M, R> add) {
        ArrayDeque<DeferredAdd<M, R>> queue = deferred;
        if (queue == null) {
            queue = new ArrayDeque<>();
            deferred = queue;
        }
        queue.addLast(add);
    }

    /**
     * Runs the deferred adds in call order, with the adds their visits defer
     * in turn, until none is left.
     */
    private void runDeferred() {
        ArrayDeque<DeferredAdd<M, R>> queue = deferred;
        if (queue == null) {
            return;
        }
        DeferredAdd<M, R> add;
        while ((add = queue.pollFirst()) != null) {
            M member = add.member();
            List<R> receivers = add.receivers();
            if (member != null) {
                visitMember(member, add.action());
            } else if (receivers != null) {
                visitReceivers(receivers, add.action());
            }
        }
    }

    private void visitReceivers(Iterable<R> receivers, PairAction<M, R> action) {
        Map<Type, List<R>> added = Maps.newLinkedHashMap();
        for (R receiver : receivers) {
            ++work;
            Type type = typeOf.apply(receiver);
            Set<R> known = receiversByType.get(type);
            if (known == null) {
                known = new InsertionOrderSet<>();
                receiversByType.put(type, known);
                for (JClass supertype : supertypes.of(type)) {
                    ++work;
                    typesBySupertype.computeIfAbsent(supertype, k -> new ArrayList<>())
                            .add(type);
                }
            }
            if (known.add(receiver)) {
                added.computeIfAbsent(type, k -> new ArrayList<>()).add(receiver);
            }
        }
        added.forEach((type, newReceivers) -> {
            for (JClass supertype : supertypes.of(type)) {
                ++work;
                Set<M> members = membersByClass.get(supertype);
                if (members != null) {
                    for (M member : members) {
                        ++work;
                        action.apply(member, type, newReceivers);
                    }
                }
            }
        });
    }

    private void visitMember(M member, PairAction<M, R> action) {
        ++work;
        JClass declaringClass = declaringClassOf.apply(member);
        if (membersByClass.computeIfAbsent(declaringClass, k -> new InsertionOrderSet<>())
                .add(member)) {
            List<Type> types = typesBySupertype.get(declaringClass);
            if (types != null) {
                for (Type type : types) {
                    ++work;
                    action.apply(member, type, receiversByType.get(type));
                }
            }
        }
    }

    /**
     * @return the objects given to this index plus the pairs it visited.
     */
    long work() {
        return work;
    }
}
