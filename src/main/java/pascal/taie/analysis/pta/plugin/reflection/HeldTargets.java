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
import pascal.taie.analysis.graph.callgraph.CallKind;
import pascal.taie.analysis.graph.callgraph.Edge;
import pascal.taie.analysis.pta.core.cs.context.Context;
import pascal.taie.analysis.pta.core.cs.element.CSCallSite;
import pascal.taie.analysis.pta.core.cs.element.CSManager;
import pascal.taie.analysis.pta.core.cs.element.CSMethod;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.cs.element.CSVar;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.analysis.pta.core.solver.Solver;
import pascal.taie.analysis.pta.plugin.util.Decisions;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

/**
 * Holds back the targets of {@code Method.invoke} calls that a premise rules
 * out ({@link Rule}), and gives them back where the premise may not hold.
 * Only targets are held, never a receiver.
 * <p>
 * When the work list is empty, each call and context gets its held targets
 * back, and keeps every target from then on, unless it has met a target the
 * rule admits and the rule {@linkplain Rule#holdsIn holds in} that context: a
 * Method object or an implementation the analysis does not know of must not
 * lose an edge. Given back is never taken back, so the result does not depend
 * on the order. A run stopped before a phase ends lacks the targets that would have
 * come back.
 * <p>
 * The premise of a rule with a {@link Holder} holds only for objects of the
 * holder class that the constructor calls its reader read made. The rule
 * stops for good, every held target of its call given back in every context,
 * when the analysis sees an object come otherwise: a call edge to a
 * constructor of the holder from any other call (a reflective
 * {@code newInstance}, a method handle, another constructor call), an object
 * at {@code this} of the holder's method that no {@code new} made (an object
 * a model made), or {@code Unsafe.allocateInstance} of the holder or a
 * subclass.
 * <p>
 * With local stops (option {@code reflection-relay-local-stops}), a holder
 * whose Methods come from a field of it ({@link Holder#field}) does not stop
 * on the first two events. When the work list is empty, its call gets back,
 * in every context and for good, each target of a Method object in that
 * field of an unknown holder object: an object at {@code this} of the
 * holder's method or of a constructor of the holder that the {@code new} of
 * no read constructor call made. Such an object carries what its
 * constructor, a model or a reflective write put in its field, and the
 * analysis sees those writes there. An object that a read construction made
 * holds that construction's argument, so the targets only it brings stay
 * held. A field object that is not a plain member (a lazy placeholder, a
 * mock) stops the rule as before. {@code Unsafe.allocateInstance} still
 * stops it for good: its object of the holder is no read construction's,
 * and one object stands for all it allocates of the class (a mock, as
 * above). The given-back targets only grow, so the result does not
 * depend on the order either.
 * <p>
 * With option {@code reflection-dmh-no-reflective}, a constructor handle of
 * the holder or a subclass ({@link #onConstructorHandle}) also stops the rule
 * for good, and one of a class the analysis cannot name stops every rule
 * ({@link #stopAll}).
 * <p>
 * With option {@code premise-relay-holders-own-new} (premise S119-P2,
 * {@link RelayHoldersOwnNew}), the rule of a holder the premise covers does
 * not stop on a constructor handle, a serialization constructor, a class the
 * analysis cannot name at a handle maker, {@code Unsafe.allocateInstance},
 * a reflective or {@code invokedynamic} call edge to a constructor of the
 * holder, or an object at {@code this} that a reflective {@code newInstance}
 * or {@code Unsafe.allocateInstance} made: under the premise none of these
 * makes an object of the holder. Every other stop stays.
 */
final class HeldTargets {

    private static final Logger logger = LogManager.getLogger(HeldTargets.class);

    /**
     * What a premise says of the targets of one {@code Method.invoke}.
     */
    interface Rule {

        /**
         * @return the {@code Method.invoke} call the rule is about
         */
        Invoke site();

        /**
         * @return whether the premise allows {@code target} at the site
         */
        boolean admits(JMethod target);

        /**
         * @return whether the premise may hold for the call in
         * {@code context} by what the analysis has found so far; asked when
         * the work list is empty
         */
        boolean holdsIn(Context context, Solver solver);

        /**
         * @return the name of the rule, for the log
         */
        String name();

        /**
         * @return the option that turns the rule on
         */
        String option();

        /**
         * @return the class whose objects the premise needs to come only
         * from the constructor calls its reader read, or {@code null}
         */
        default @Nullable Holder holder() {
            return null;
        }
    }

    /**
     * The class whose objects a premise needs to come only from
     * {@code constructions}.
     *
     * @param holder        the class
     * @param holderThis    {@code this} of the method of {@code holder} on the
     *                      path to the call
     * @param constructions the calls of constructors of {@code holder} that
     *                      the reader read
     * @param field         the field of {@code holder} whose Method the call
     *                      calls, or {@code null} when the Methods come from
     *                      elsewhere (then every stop is global)
     */
    record Holder(JClass holder, Var holderThis, Set<Invoke> constructions, @Nullable JField field) {
    }

    /**
     * Adds a target of a call in a context, as the model adds the others.
     */
    interface TargetAdder {
        void add(Context context, Invoke invoke, JMethod target);
    }

    /**
     * A call in a context.
     */
    private record Key(Context context, Invoke site) {
    }

    private final Map<Invoke, Rule> rules = Maps.newLinkedHashMap();

    /**
     * The call of the rule of each holder class.
     */
    private final Map<JClass, Invoke> holders = Maps.newMap();

    /**
     * The call of the rule of {@code this} of the method of each holder.
     */
    private final Map<Var, Invoke> holderThis = Maps.newMap();

    /**
     * The constructor calls of the holders that their readers read.
     */
    private final Set<Invoke> constructions = Sets.newSet();

    /**
     * The holders of the calls whose stops are local, in rule order.
     */
    private final Map<Invoke, Holder> localHolders = Maps.newLinkedHashMap();

    /**
     * The receivers of the read constructor calls of the local holders: the
     * variables that {@code new} of a read construction assigns.
     */
    private final Set<Var> readBases = Sets.newSet();

    /**
     * The targets each call with a local stop gets back for good.
     */
    private final Map<Invoke, Set<JMethod>> freed = Maps.newMap();

    /**
     * The constructors in a context that a call other than a read
     * construction reached, per call with a local stop.
     */
    private final Map<Invoke, Set<CSMethod>> otherConstructions = Maps.newMap();

    private final Map<Key, Set<JMethod>> held = Maps.newLinkedHashMap();

    /**
     * The calls in a context that met a target their rule admits.
     */
    private final Set<Key> met = Sets.newSet();

    private final Set<Key> released = Sets.newSet();

    /**
     * The calls that keep every target from now on, in every context.
     */
    private final Set<Invoke> stopped = Sets.newSet();

    /**
     * The calls whose holder premise S119-P2 covers (option
     * {@code premise-relay-holders-own-new}, {@link RelayHoldersOwnNew}):
     * no constructor handle, reflective construction, serialization
     * constructor or {@code Unsafe.allocateInstance} stops them.
     */
    private final Set<Invoke> ownNew = Sets.newSet();

    /**
     * The calls of {@link #ownNew} whose first stop the premise left out is
     * logged.
     */
    private final Set<Invoke> ownNewLogged = Sets.newSet();

    /**
     * Every stop that happened and every one the premise left out, with its
     * reason; the log names only the first of the latter.
     */
    private final Set<Decisions.Decision> stops = Sets.newLinkedSet();

    /**
     * @return the targets held back at the end, with the call and context of
     * each, the option that holds the targets of each such call, and the stops
     */
    Set<Decisions.Decision> decisions() {
        Set<Decisions.Decision> decisions = Sets.newLinkedSet();
        decisions.addAll(stops);
        held.keySet().forEach(key -> decisions.add(new Decisions.Decision(
                "held-by", key.site(), null, rules.get(key.site()).option())));
        held.forEach((key, targets) -> targets.forEach(target -> decisions.add(
                new Decisions.Decision("held-target", key.site(), key.context(), target.toString()))));
        return decisions;
    }

    HeldTargets(List<? extends Rule> rules) {
        this(rules, false);
    }

    /**
     * @param localStops whether a holder with a {@link Holder#field} stops
     *                   locally (see the class comment)
     */
    HeldTargets(List<? extends Rule> rules, boolean localStops) {
        this(rules, localStops, null);
    }

    /**
     * @param localStops whether a holder with a {@link Holder#field} stops
     *                   locally (see the class comment)
     * @param premise    premise S119-P2 for its holders, or {@code null};
     *                   refused with {@code localStops}
     */
    HeldTargets(List<? extends Rule> rules, boolean localStops, @Nullable RelayHoldersOwnNew premise) {
        if (localStops && premise != null) {
            throw new IllegalArgumentException(RelayHoldersOwnNew.OPTION + " is refused with local stops");
        }
        for (Rule rule : rules) {
            this.rules.put(rule.site(), rule);
            Holder holder = rule.holder();
            if (holder != null) {
                holders.put(holder.holder(), rule.site());
                holderThis.put(holder.holderThis(), rule.site());
                constructions.addAll(holder.constructions());
                if (premise != null && premise.covers(holder.holder())) {
                    ownNew.add(rule.site());
                }
                if (localStops && holder.field() != null) {
                    localHolders.put(rule.site(), holder);
                    for (Invoke construction : holder.constructions()) {
                        if (construction.getInvokeExp() instanceof InvokeInstanceExp exp) {
                            readBases.add(exp.getBase());
                        }
                    }
                }
            }
        }
    }

    /**
     * @return whether {@code target} of {@code invoke} in {@code context} is
     * held back; then it is kept for {@link #release}
     */
    boolean holds(Context context, Invoke invoke, JMethod target) {
        Rule rule = rules.get(invoke);
        if (rule == null || stopped.contains(invoke)) {
            return false;
        }
        Key key = new Key(context, invoke);
        if (rule.admits(target)) {
            met.add(key);
            return false;
        }
        if (released.contains(key) || freed.getOrDefault(invoke, Set.of()).contains(target)) {
            return false;
        }
        held.computeIfAbsent(key, k -> Sets.newLinkedSet()).add(target);
        return true;
    }

    /**
     * Gives back, first, the targets that unknown objects of the local
     * holders carry (see the class comment); then the held targets of each
     * call and context that met no admitted target or whose rule does not
     * hold there, which keep every target there from now on.
     */
    void release(Solver solver, TargetAdder adder) {
        for (Map.Entry<Invoke, Holder> entry : localHolders.entrySet()) {
            if (!stopped.contains(entry.getKey())) {
                releaseLocal(entry.getKey(), entry.getValue(), solver, adder);
            }
        }
        for (Key key : List.copyOf(held.keySet())) {
            Rule rule = rules.get(key.site());
            boolean metAdmitted = met.contains(key);
            if (!metAdmitted || !rule.holdsIn(key.context(), solver)) {
                Set<JMethod> back = held.remove(key);
                released.add(key);
                logger.info("Held targets: {} of {} ({}) back in context {}, {}", back.size(),
                        key.site(), rule.name(), key.context(),
                        metAdmitted ? "the premise may not hold there" : "no admitted target met");
                back.forEach(target -> adder.add(key.context(), key.site(), target));
            }
        }
    }

    /**
     * Gives the call {@code site} back, for good, each target of a Method
     * object in {@code holder}'s field of an unknown holder object; stops the
     * rule when that field holds an object that is not a plain member.
     */
    private void releaseLocal(Invoke site, Holder holder, Solver solver, TargetAdder adder) {
        JField field = holder.field();
        if (field == null) {
            return;
        }
        CSManager csManager = solver.getCSManager();
        for (CSMethod constructor : otherConstructions.getOrDefault(site, Set.of())) {
            Var self = constructor.getMethod().getIR().getThis();
            boolean unknownSelf = self != null && solver.getPointsToSetOf(
                    csManager.getCSVar(constructor.getContext(), self)).objects()
                    .anyMatch(obj -> !isReadMade(obj, holder));
            if (!unknownSelf) {
                // the call passed no object whose field could be read
                stop(site, "constructor " + constructor + " is reached by another call"
                        + " with no object at this that no read construction made", adder);
                return;
            }
        }
        Set<JMethod> siteFreed = freed.computeIfAbsent(site, s -> Sets.newSet());
        List<JMethod> newlyFreed = new ArrayList<>();
        for (Var self : selves(holder)) {
            for (CSVar csSelf : List.copyOf(csManager.getCSVarsOf(self))) {
                for (CSObj obj : solver.getPointsToSetOf(csSelf)) {
                    if (isReadMade(obj, holder)) {
                        continue;
                    }
                    for (CSObj value : solver.getPointsToSetOf(csManager.getInstanceField(obj, field))) {
                        if (!(value.getObject().getAllocation() instanceof JMethod target)) {
                            stop(site, field + " of " + obj.getObject() + ", which no read construction made,"
                                    + " holds " + value.getObject() + ", which is no plain member", adder);
                            return;
                        }
                        if (siteFreed.add(target)) {
                            newlyFreed.add(target);
                        }
                    }
                }
            }
        }
        if (newlyFreed.isEmpty()) {
            return;
        }
        int back = 0;
        for (Key key : List.copyOf(held.keySet())) {
            if (key.site() == site) {
                Set<JMethod> keyHeld = held.get(key);
                for (JMethod target : newlyFreed) {
                    if (keyHeld.remove(target)) {
                        back++;
                        adder.add(key.context(), site, target);
                    }
                }
                if (keyHeld.isEmpty()) {
                    held.remove(key);
                }
            }
        }
        logger.info("Held targets: {} frees {} targets ({} held targets back) that holder objects"
                + " no read construction made carry", rules.get(site).name(), newlyFreed.size(), back);
    }

    /**
     * @return {@code this} of the holder's method and of each constructor of
     * the holder with a body
     */
    private static List<Var> selves(Holder holder) {
        List<Var> selves = new ArrayList<>();
        selves.add(holder.holderThis());
        for (JMethod method : holder.holder().getDeclaredMethods()) {
            if (method.isConstructor() && !method.isAbstract() && !method.isNative()) {
                Var self = method.getIR().getThis();
                if (self != null) {
                    selves.add(self);
                }
            }
        }
        return selves;
    }

    /**
     * @return whether the {@code new} of a read constructor call of
     * {@code holder} made {@code obj}
     */
    private boolean isReadMade(CSObj obj, Holder holder) {
        return obj.getObject() instanceof NewObj newObj
                && newObj.getType().equals(holder.holder().getType())
                && readBases.contains(newObj.getAllocation().getLValue());
    }

    /**
     * Stops the rule of a holder when {@code edge} reaches a constructor of
     * the holder otherwise than by a plain call that its reader read; with a
     * local stop, {@link #release} reads the object instead.
     */
    void onNewCallEdge(Edge<CSCallSite, CSMethod> edge, TargetAdder adder) {
        JMethod callee = edge.getCallee().getMethod();
        if (!callee.isConstructor()) {
            return;
        }
        Invoke site = holders.get(callee.getDeclaringClass());
        if (site == null || stopped.contains(site)) {
            return;
        }
        Invoke call = edge.getCallSite().getCallSite();
        boolean read = edge.getKind() == CallKind.SPECIAL && constructions.contains(call)
                && call.getMethodRef().resolveNullable() == callee;
        if (!read && ownNew.contains(site) && RelayHoldersOwnNew.isRuledOut(edge)) {
            leftOut(site, () -> "constructor " + callee + " is reached by the " + edge.getKind() + " call " + call);
        } else if (!read && localHolders.containsKey(site)) {
            otherConstructions.computeIfAbsent(site, s -> Sets.newLinkedSet()).add(edge.getCallee());
        } else if (!read) {
            stop(site, "constructor " + callee + " is reached by the " + edge.getKind() + " call " + call,
                    adder);
        }
    }

    /**
     * Stops the rule of a holder when an object that no {@code new} made
     * arrives at {@code this} of the holder's method; with a local stop,
     * {@link #release} reads the object instead.
     */
    void onNewPointsToSet(CSVar csVar, PointsToSet pts, TargetAdder adder) {
        Invoke site = holderThis.get(csVar.getVar());
        if (site == null || stopped.contains(site) || localHolders.containsKey(site)) {
            return;
        }
        for (CSObj obj : pts) {
            if (obj.getObject() instanceof NewObj) {
                continue;
            }
            if (ownNew.contains(site) && RelayHoldersOwnNew.isRuledOut(obj.getObject())) {
                leftOut(site, () -> "this of " + csVar.getVar().getMethod() + " gets " + obj.getObject());
            } else {
                stop(site, "this of " + csVar.getVar().getMethod() + " gets " + obj.getObject()
                        + ", which no new made", adder);
                return;
            }
        }
    }

    /**
     * Stops the rule of a holder when {@code Unsafe.allocateInstance} gets
     * the holder or a subclass of it, local stop or not.
     */
    void onAllocateInstance(JClass allocated, Invoke call, TargetAdder adder) {
        stopHolders(allocated, () -> call + " allocates " + allocated + " without a constructor", adder);
    }

    /**
     * Stops the rule of a holder when a constructor method handle (or a
     * serialization constructor) of the holder or a subclass of it is made,
     * local stop or not: its objects come from no read construction, and the
     * analysis sees no call edge for the handle's invocation (option
     * {@code reflection-dmh-no-reflective}, which cuts the
     * {@code DirectMethodHandle} path to {@link #onAllocateInstance}).
     *
     * @param allocated the class whose objects the handle makes
     * @param maker     where the handle is made, for the log (built only
     *                  when a rule stops)
     */
    void onConstructorHandle(JClass allocated, Supplier<String> maker, TargetAdder adder) {
        stopHolders(allocated, () -> maker.get() + " makes a constructor handle of " + allocated, adder);
    }

    /**
     * Stops the rule of every holder, local stop or not: a constructor
     * handle is made of a class the analysis cannot name.
     *
     * @param reason the text for the log, built only when a rule stops
     */
    void stopAll(Supplier<String> reason, TargetAdder adder) {
        for (Invoke site : List.copyOf(holders.values())) {
            stopUnlessOwnNew(site, reason, adder);
        }
    }

    /**
     * @param reason the text for the log, built only when a rule stops
     */
    private void stopHolders(JClass allocated, Supplier<String> reason, TargetAdder adder) {
        for (JClass c = allocated; c != null; c = c.getSuperClass()) {
            Invoke site = holders.get(c);
            if (site != null) {
                stopUnlessOwnNew(site, reason, adder);
            }
        }
    }

    /**
     * Stops the rule of {@code site} for a constructor handle, a
     * serialization constructor or {@code Unsafe.allocateInstance}, unless
     * premise S119-P2 covers its holder.
     */
    private void stopUnlessOwnNew(Invoke site, Supplier<String> reason, TargetAdder adder) {
        if (stopped.contains(site)) {
            return;
        }
        if (ownNew.contains(site)) {
            leftOut(site, reason);
        } else {
            stop(site, reason.get(), adder);
        }
    }

    /**
     * Logs the first stop of {@code site} that premise S119-P2 leaves out.
     */
    private void leftOut(Invoke site, Supplier<String> reason) {
        String why = reason.get();
        stops.add(new Decisions.Decision("held-stop-left-out", site, null, why));
        if (ownNewLogged.add(site)) {
            logger.info("Held targets: {} not stopped ({}, premise S119-P2), first: {}",
                    rules.get(site).name(), RelayHoldersOwnNew.OPTION, why);
        }
    }

    /**
     * Keeps every target of the call {@code site} from now on, and gives back
     * what it held in every context.
     */
    private void stop(Invoke site, String reason, TargetAdder adder) {
        stopped.add(site);
        stops.add(new Decisions.Decision("held-stopped", site, null, reason));
        int back = 0;
        for (Key key : List.copyOf(held.keySet())) {
            if (key.site() == site) {
                Set<JMethod> keyHeld = held.remove(key);
                released.add(key);
                back += keyHeld.size();
                keyHeld.forEach(target -> adder.add(key.context(), key.site(), target));
            }
        }
        logger.info("Held targets: {} stopped for good, {} held targets back: {}",
                rules.get(site).name(), back, reason);
    }
}
