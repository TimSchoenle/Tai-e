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

package pascal.taie.analysis.pta.plugin.util;

import org.jspecify.annotations.Nullable;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.language.classes.JMethod;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.BitSet;
import java.util.Comparator;
import java.util.List;
import java.util.Map;
import java.util.stream.IntStream;

/**
 * What the rules of the analysis refused where they refused it: per rule and
 * place the number of different things (methods, fields, classes, types) and
 * their names in the order of their texts. A place that lost very many names
 * only the first of them. A rule tells it where it decides, so nothing is
 * looked at twice.
 * <p>
 * A thing refused in several contexts or several times counts once, so the
 * numbers do not depend on the order of the analysis. A rule that may give
 * back what it refused tells only what is refused in the end, or
 * {@linkplain #forget forgets} the place before it decides again.
 * <p>
 * Rules that are always on are named {@link #ABSTRACT_CLASS}, {@link #ARGUMENT_COUNT} and
 * {@link #ARGUMENT_TYPE}; every other name is that of an option. The one of the
 * solver ({@code Solver.getLeftOut()}) stands in the result under {@link #KEY}.
 * For one thread only.
 */
public final class LeftOut {

    public static final String KEY = LeftOut.class.getName();

    /** {@code newInstance} of an abstract class throws. */
    public static final String ABSTRACT_CLASS = "abstract-class";

    /** The call passes another number of arguments than the target takes. */
    public static final String ARGUMENT_COUNT = "argument-count";

    /** The call passes an argument that the target's parameter does not admit. */
    public static final String ARGUMENT_TYPE = "argument-type";

    /** Up to how many methods a row names all of them. */
    static final int ALL_METHODS = 100_000;

    /** Up to how many things that are no methods a row names all of them. */
    static final int ALL_OTHERS = 1_000;

    /** How many names a row has that does not name all. */
    static final int FIRST = 3;

    /**
     * What one rule refused at one place.
     *
     * @param rule   the name of the option or of the rule
     * @param method the method of the statement or of the parameter
     * @param stmt   the statement where it was refused, or {@code null} for a
     *               parameter
     * @param param  if there is no statement, the index of the parameter that
     *               did not get the things, or {@link #THIS}
     * @param number how many different things were refused
     * @param names  their names in the order of their texts: all, or fewer
     *               than {@code number} if they are too many
     */
    public record Row(String rule, JMethod method, @Nullable Stmt stmt, int param,
                      int number, List<String> names) {
    }

    /**
     * The index of the parameter {@code this}; also that of a place that is
     * a statement.
     */
    public static final int THIS = -1;

    private record Place(String rule, JMethod method, @Nullable Stmt stmt, int param) {
    }

    private final Map<Place, BitSet> refused = Maps.newLinkedHashMap();

    private final Map<Object, Integer> ids = Maps.newMap();

    private final List<Object> things = new ArrayList<>();

    /** The place told last: a call refuses many things one after another. */
    private @Nullable Place last;

    private BitSet lastRefused = new BitSet();

    /**
     * {@code rule} refused {@code thing} at {@code call}.
     */
    public void add(String rule, Invoke call, Object thing) {
        add(rule, call.getContainer(), call, thing);
    }

    /**
     * {@code rule} refused {@code thing} at statement {@code stmt} of
     * {@code method}.
     */
    public void add(String rule, JMethod method, Stmt stmt, Object thing) {
        add(rule, method, stmt, THIS, thing);
    }

    /**
     * {@code rule} kept {@code thing} away from a parameter of {@code method},
     * or from {@link #THIS}.
     */
    public void add(String rule, JMethod method, int param, Object thing) {
        add(rule, method, null, param, thing);
    }

    private void add(String rule, JMethod method, @Nullable Stmt stmt, int param, Object thing) {
        Place place = last;
        if (place == null || place.stmt != stmt || place.method != method || place.param != param
                || !place.rule.equals(rule)) {
            place = new Place(rule, method, stmt, param);
            last = place;
            lastRefused = refused.computeIfAbsent(place, p -> new BitSet());
        }
        Integer id = ids.get(thing);
        if (id == null) {
            id = things.size();
            ids.put(thing, id);
            things.add(thing);
        }
        lastRefused.set(id);
    }

    /**
     * {@code rule} decides anew at {@code call}: nothing is refused there yet.
     */
    public void forget(String rule, Invoke call) {
        refused.remove(new Place(rule, call.getContainer(), call, THIS));
        last = null;
    }

    /**
     * @return one row per rule and place where something was refused
     */
    public List<Row> rows() {
        String[] names = things.stream().map(Object::toString).toArray(String[]::new);
        int[] byName = IntStream.range(0, names.length).boxed()
                .sorted(Comparator.comparing(id -> names[id])).mapToInt(Integer::intValue).toArray();
        int[] ranks = new int[names.length];
        for (int rank = 0; rank < byName.length; ++rank) {
            ranks[byName[rank]] = rank;
        }
        List<Row> rows = new ArrayList<>();
        refused.forEach((place, some) -> rows.add(new Row(place.rule,
                place.method, place.stmt, place.param, some.cardinality(),
                some.stream().map(id -> ranks[id]).sorted().limit(namesOf(some))
                        .mapToObj(rank -> names[byName[rank]]).toList())));
        return rows;
    }

    /**
     * @return how many of the things of a place are named
     */
    private int namesOf(BitSet some) {
        int number = some.cardinality();
        boolean methods = number <= ALL_METHODS && some.stream().allMatch(id -> things.get(id) instanceof JMethod);
        return number <= (methods ? ALL_METHODS : ALL_OTHERS) ? number : FIRST;
    }
}
