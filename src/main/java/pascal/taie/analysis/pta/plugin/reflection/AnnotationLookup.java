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
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.plugin.util.CSObjs;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.annotation.Annotation;
import pascal.taie.language.classes.JClass;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.function.Consumer;

/**
 * The answers of {@code Class.getAnnotation(Class)} for a set of receiver
 * classes and a set of annotation classes (option
 * {@code reflection-annotation-index}), in the order and with the
 * repetitions of the cross product that {@link OthersModel} walks without
 * the option: for each receiver class in the order of its set, the
 * annotation of that class whose type is the class of an annotation class
 * object, once per such object in the order of its set.
 * <p>
 * A receiver class without annotations answers nothing for any annotation
 * class, so it is passed over without reading the annotation classes. For
 * the others, the annotation classes are read once per call into the
 * positions of their names, and each annotation of the receiver class is
 * looked up there: the work is the receiver classes plus, if one has
 * annotations, the annotation classes, not their product.
 */
final class AnnotationLookup {

    /**
     * The system property that turns on verify mode for the lookups made
     * from then on: each receiver class with annotations is also answered
     * by the cross product, and a different sequence throws.
     */
    static final String VERIFY_PROPERTY = "spd.annotationlookup.verify";

    private final boolean verify = Boolean.getBoolean(VERIFY_PROPERTY);

    private final PointsToSet annoClasses;

    /**
     * The positions of each annotation type name among the annotation
     * class objects that are classes, built on first use.
     */
    private @Nullable Map<String, int[]> positions;

    /**
     * The annotation type names in the order of the annotation classes,
     * kept only in verify mode.
     */
    private @Nullable List<String> names;

    /**
     * @param annoClasses the annotation class objects, not changed while
     *                    this lookup is used
     */
    AnnotationLookup(PointsToSet annoClasses) {
        this.annoClasses = annoClasses;
    }

    /**
     * Passes each answer for the receiver class to {@code action}, in the
     * order of the cross product.
     */
    void forEachAnswer(JClass baseClass, Consumer<Annotation> action) {
        Collection<Annotation> annotations = baseClass.getAnnotations();
        if (annotations.isEmpty()) {
            return;
        }
        Map<String, int[]> pos = positions();
        List<Annotation> answers = annotations.size() == 1
                ? answersOfOne(annotations.iterator().next(), pos)
                : answersOfMany(annotations, pos);
        if (verify) {
            verify(baseClass, answers);
        }
        answers.forEach(action);
    }

    private static List<Annotation> answersOfOne(Annotation annotation, Map<String, int[]> pos) {
        int[] at = pos.get(annotation.getType());
        if (at == null) {
            return List.of();
        }
        List<Annotation> answers = new ArrayList<>(at.length);
        for (int ignored : at) {
            answers.add(annotation);
        }
        return answers;
    }

    private static List<Annotation> answersOfMany(Collection<Annotation> annotations,
                                                  Map<String, int[]> pos) {
        // (position, index of the annotation) pairs, sorted by position
        List<Annotation> byIndex = new ArrayList<>(annotations);
        long[] keys = new long[0];
        int count = 0;
        for (int i = 0; i < byIndex.size(); ++i) {
            int[] at = pos.get(byIndex.get(i).getType());
            if (at == null) {
                continue;
            }
            if (count + at.length > keys.length) {
                keys = Arrays.copyOf(keys, Math.max(2 * keys.length, count + at.length));
            }
            for (int p : at) {
                keys[count++] = ((long) p << 32) | i;
            }
        }
        Arrays.sort(keys, 0, count);
        List<Annotation> answers = new ArrayList<>(count);
        for (int k = 0; k < count; ++k) {
            answers.add(byIndex.get((int) keys[k]));
        }
        return answers;
    }

    private Map<String, int[]> positions() {
        Map<String, int[]> pos = positions;
        if (pos == null) {
            pos = Maps.newHybridMap();
            List<String> order = verify ? new ArrayList<>() : null;
            int p = 0;
            for (CSObj annoClass : annoClasses) {
                JClass annoClazz = CSObjs.toClass(annoClass);
                if (annoClazz != null) {
                    String name = annoClazz.getName();
                    int[] at = pos.get(name);
                    if (at == null) {
                        at = new int[]{p};
                    } else {
                        at = Arrays.copyOf(at, at.length + 1);
                        at[at.length - 1] = p;
                    }
                    pos.put(name, at);
                    if (order != null) {
                        order.add(name);
                    }
                    ++p;
                }
            }
            positions = pos;
            names = order;
        }
        return pos;
    }

    private void verify(JClass baseClass, List<Annotation> answers) {
        List<Annotation> expected = new ArrayList<>();
        for (String name : Objects.requireNonNull(names)) {
            Annotation a = baseClass.getAnnotation(name);
            if (a != null) {
                expected.add(a);
            }
        }
        if (!expected.equals(answers)) {
            throw new IllegalStateException("annotation lookup of " + baseClass
                    + ": " + answers + ", the cross product gives " + expected);
        }
    }
}
