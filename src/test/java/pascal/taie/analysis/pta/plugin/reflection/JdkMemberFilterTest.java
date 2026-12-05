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

import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.element.ArrayIndex;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.pts.PointsToSet;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The fields core reflection never returns (fixture
 * {@code reflsound/JdkFilteredFields}): {@link JdkMemberFilter} reads
 * {@code Reflection.fieldFilterMap} from the JDK's class initializer, and
 * reflection inference gives no Field object of such a field, so
 * {@code Field.set} cannot store into it.
 */
class JdkMemberFilterTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "JdkFilteredFields";

    private static PointerAnalysisResult pta;

    @BeforeAll
    static void analyse() {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true");
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + options});
        pta = World.get().getResult(PointerAnalysis.ID);
    }

    @Test
    void theFilterHoldsTheJdksListedFieldsOnly() {
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JdkMemberFilter filter = JdkMemberFilter.of(hierarchy);
        JClass clazz = Objects.requireNonNull(hierarchy.getJREClass("java.lang.Class"));
        JClass field = Objects.requireNonNull(hierarchy.getJREClass("java.lang.reflect.Field"));
        assertTrue(filter.hides(clazz.getDeclaredField("classData")));
        assertTrue(filter.hides(clazz.getDeclaredField("classLoader")));
        assertFalse(filter.hides(clazz.getDeclaredField("reflectionData")));
        assertTrue(field.getDeclaredFields().stream().allMatch(filter::hides));
    }

    @Test
    void getDeclaredFieldsGivesNoFilteredField() {
        Set<String> classFields = fieldNames("classFields");
        assertTrue(classFields.contains("reflectionData"), classFields::toString);
        assertFalse(classFields.contains("classData"), classFields::toString);
        assertFalse(classFields.contains("classLoader"), classFields::toString);
        assertEquals(Set.of(), fieldNames("fieldFields"));
    }

    @Test
    void getDeclaredFieldOfAFilteredNameGivesNothing() {
        assertEquals(Set.of(), pta.getPointsToSet(staticField("named")));
    }

    @Test
    void fieldSetStoresOnlyIntoUnfilteredFields() {
        JClass clazz = Objects.requireNonNull(World.get().getClassHierarchy().getJREClass("java.lang.Class"));
        JField classData = clazz.getDeclaredField("classData");
        JField reflectionData = clazz.getDeclaredField("reflectionData");
        Set<String> intoClassData = new TreeSet<>();
        Set<String> intoReflectionData = new TreeSet<>();
        pta.getObjects().stream()
                .filter(obj -> obj.getType().getName().equals("java.lang.Class"))
                .forEach(base -> {
                    pta.getPointsToSet(base, classData).forEach(o -> intoClassData.add(o.getType().getName()));
                    pta.getPointsToSet(base, reflectionData).forEach(o -> intoReflectionData.add(o.getType().getName()));
                });
        assertTrue(intoReflectionData.contains("java.lang.ref.SoftReference"), intoReflectionData::toString);
        assertFalse(intoClassData.contains("java.lang.ref.SoftReference"), intoClassData::toString);
    }

    private static JField staticField(String name) {
        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        return Objects.requireNonNull(main.getDeclaredField(name));
    }

    /**
     * The names of the fields whose Field objects the array in static field
     * {@code name} holds.
     */
    private static Set<String> fieldNames(String name) {
        Set<Obj> arrays = pta.getPointsToSet(staticField(name));
        return pta.getArrayIndexes().stream()
                .filter(index -> arrays.contains(index.getArray().getObject()))
                .flatMap(JdkMemberFilterTest::objects)
                .map(CSObj::getObject)
                .filter(obj -> obj.getAllocation() instanceof JField)
                .map(obj -> ((JField) obj.getAllocation()).getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    /**
     * The objects of an array index; an index the solver never gave a set
     * (null) holds nothing.
     */
    private static Stream<CSObj> objects(ArrayIndex index) {
        PointsToSet pts = index.getPointsToSet();
        return pts == null ? Stream.empty() : pts.objects();
    }
}
