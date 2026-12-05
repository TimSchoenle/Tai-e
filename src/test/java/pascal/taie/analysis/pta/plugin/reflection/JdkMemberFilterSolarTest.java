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

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;

import static org.junit.jupiter.api.Assertions.assertFalse;

/**
 * The fields core reflection never returns, under Solar inference (fixture
 * {@code reflsound/JdkFilteredFields}): Solar makes its own Field objects,
 * so {@code Field.get} and {@code Field.set} filter the fields themselves.
 */
class JdkMemberFilterSolarTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "JdkFilteredFields";

    @Test
    void fieldSetNeverStoresIntoAFilteredField() {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:solar");
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + options});
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass clazz = Objects.requireNonNull(World.get().getClassHierarchy().getJREClass("java.lang.Class"));
        JField classData = clazz.getDeclaredField("classData");
        Set<String> intoClassData = new TreeSet<>();
        pta.getObjects().stream()
                .filter(obj -> obj.getType().getName().equals("java.lang.Class"))
                .forEach(base -> pta.getPointsToSet(base, classData)
                        .forEach(o -> intoClassData.add(o.getType().getName())));
        assertFalse(intoClassData.contains("java.lang.ref.SoftReference"), intoClassData::toString);
    }
}
