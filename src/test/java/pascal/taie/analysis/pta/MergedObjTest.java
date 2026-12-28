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

package pascal.taie.analysis.pta;

import org.junit.jupiter.api.Test;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.heap.MergedObj;
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.analysis.pta.toolkit.PointerAnalysisResultEx;
import pascal.taie.analysis.pta.toolkit.PointerAnalysisResultExImpl;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.util.Objects;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertInstanceOf;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The object that stands for all string builders: two methods of the fixture
 * allocate one, and no answer about the merged object is that of the
 * allocation site the solver found first.
 */
public class MergedObjTest {

    private static final String MAIN = "BackPropagation";

    @Test
    void aMergedObjectBelongsToEachOfItsAllocators() {
        OrderShuffleTest.solve("taint", MAIN, "only-app:true;cs:ci", null);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Obj builders = pta.getObjects().stream()
                .filter(obj -> obj.getType().getName().equals("java.lang.StringBuilder"))
                .collect(Collectors.collectingAndThen(Collectors.toList(), found -> {
                    assertEquals(1, found.size());
                    return found.get(0);
                }));
        assertInstanceOf(MergedObj.class, builders);
        assertEquals(Optional.empty(), builders.getContainerMethod());
        assertEquals(builders.getType(), builders.getContainerType());

        JClass main = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN));
        Set<JMethod> allocators = Set.of(
                Objects.requireNonNull(main.getDeclaredMethod("<init>")),
                Objects.requireNonNull(main.getDeclaredMethod("taintStringBuilderVar")));
        assertEquals(allocators, MergedObj.allocatorsOf(builders).collect(Collectors.toSet()));
        PointerAnalysisResultEx ex = new PointerAnalysisResultExImpl(pta, true);
        for (JMethod allocator : allocators) {
            assertTrue(ex.getObjectsAllocatedIn(allocator).contains(builders), allocator.toString());
        }
    }
}
