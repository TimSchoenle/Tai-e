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

package pascal.taie.analysis.pta.core.heap;

import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.Type;
import pascal.taie.util.collection.Maps;
import pascal.taie.util.collection.Sets;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Consumer;

/**
 * Option {@code reflective-array-merge-classes}: {@code getClass()} on a
 * merged array object ({@link MergedArrayObjs}) gives ONE class object that
 * stands for the classes of all arrays the merged object stands for, instead
 * of one class constant per array type. The class objects of arrays differ in
 * few answers only, yet each of them would flow through every variable of
 * type {@code Object}.
 * <p>
 * No answer is lost. A model that is an
 * {@link pascal.taie.analysis.pta.plugin.util.AnalysisModelPlugin} never
 * meets the object: its handlers get the class constants of the members in
 * its place, also of those that join later. Code that reads points-to sets
 * itself asks {@code CSObjs}: {@code toClass} answers as for each array
 * class, {@code toTypeOrArray} is for a question that every array of
 * reference elements answers alike, and {@code toType}, which cannot answer
 * for many types, tells the class that asked ({@link #unread()}).
 */
public final class MergedArrayClasses {

    public static final String OPTION = "reflective-array-merge-classes";

    /**
     * The key in the result of the pointer analysis: a read-only map from
     * each such class object to the array types it stands for.
     */
    public static final String KEY = MergedArrayClasses.class.getName();

    /**
     * Descriptor of the class objects; the allocation is that of the merged
     * array, so each has a name of its own.
     */
    public static final Descriptor DESC = () -> "MergedArrayClass";

    /**
     * Who asked such an object for its one type. Static, as those who ask
     * know no solver; emptied when a solver makes this class.
     */
    private static final Set<String> UNREAD = Sets.newConcurrentSet();

    private final HeapModel heapModel;

    private final Type classType;

    /**
     * The class objects by the merged arrays.
     */
    private final Map<Obj, Merged> byArray = Maps.newLinkedHashMap();

    /**
     * @param classType the type {@code java.lang.Class}
     */
    public MergedArrayClasses(HeapModel heapModel, Type classType) {
        this.heapModel = heapModel;
        this.classType = classType;
        UNREAD.clear();
    }

    /**
     * @return whether {@code obj} is the class object of merged arrays
     */
    public static boolean isMerged(Obj obj) {
        return obj instanceof MockObj mock && mock.getDescriptor() == DESC;
    }

    /**
     * Notes that {@code asker} asked such an object what it cannot answer.
     */
    public static void tellUnread(Class<?> asker) {
        UNREAD.add(asker.getName());
    }

    /**
     * @return the names of the classes that asked what the object cannot
     * answer: what they found may be too much or too little
     */
    public static Set<String> unread() {
        return Collections.unmodifiableSet(UNREAD);
    }

    /**
     * @return the class object of {@code array}, a merged array object
     */
    public Merged of(Obj array) {
        return byArray.computeIfAbsent(array, a -> new Merged(heapModel.getMockObj(
                DESC, a.getAllocation(), classType, ((Invoke) a.getAllocation()).getContainer())));
    }

    /**
     * @return all class objects made so far
     */
    public Collection<Merged> all() {
        return Collections.unmodifiableCollection(byArray.values());
    }

    /**
     * Hands the members that joined to those who listen.
     */
    public void tellNewMembers() {
        List.copyOf(byArray.values()).forEach(Merged::tellNewMembers);
    }

    /**
     * @return the map of {@link #KEY}
     */
    public Map<Obj, Set<ArrayType>> members() {
        Map<Obj, Set<ArrayType>> members = Maps.newMap();
        byArray.values().forEach(merged -> members.put(merged.obj,
                Collections.unmodifiableSet(merged.members)));
        return Collections.unmodifiableMap(members);
    }

    /**
     * One class object and the array types it stands for.
     */
    public static final class Merged {

        private final Obj obj;

        private final Set<ArrayType> members = Sets.newLinkedSet();

        /**
         * The members that the listeners do not know yet.
         */
        private final Set<ArrayType> fresh = Sets.newLinkedSet();

        private final List<Consumer<Collection<ArrayType>>> listeners = new ArrayList<>();

        private Merged(Obj obj) {
            this.obj = obj;
        }

        public Obj obj() {
            return obj;
        }

        public void add(ArrayType type) {
            if (members.add(type)) {
                fresh.add(type);
            }
        }

        /**
         * @return the members so far, also those that
         * {@link #tellNewMembers} has still to tell
         */
        public Collection<ArrayType> members() {
            return Collections.unmodifiableSet(members);
        }

        /**
         * Calls {@code listener} with the members that join later.
         */
        public void listen(Consumer<Collection<ArrayType>> listener) {
            listeners.add(listener);
        }

        private void tellNewMembers() {
            if (!fresh.isEmpty()) {
                List<ArrayType> told = List.copyOf(fresh);
                fresh.clear();
                List.copyOf(listeners).forEach(listener -> listener.accept(told));
            }
        }
    }
}
