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
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-encapsulated-fields} (fixture
 * {@code reflsound/EncapsulatedFieldSet}).
 */
class EncapsulatedFieldsTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String MAIN = "EncapsulatedFieldSet";

    private static final String MAIN_METHOD = "<" + MAIN + ": void main(java.lang.String[])>";

    @Test
    void anApplicationsFieldSetOfAnEncapsulatedJdkFieldWaits() {
        assertTrue(arraysOfMainIn(run(false)), "off: the store happens");
        assertFalse(arraysOfMainIn(run(true)), "on: the store waits");
    }

    @Test
    void anApplicationsOwnPrivateFieldIsStillSet() {
        assertEquals(Set.of("EfsValue"), ownValues(run(true)));
    }

    @Test
    void openingAFieldRunsTheAccessesThatWaitedForIt() {
        run(true);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass list = Objects.requireNonNull(hierarchy.getJREClass("java.util.ArrayList"));
        JClass app = Objects.requireNonNull(hierarchy.getClass(MAIN));
        JField data = list.getDeclaredField("elementData");
        JField size = list.getDeclaredField("size");
        EncapsulatedFields fields = new EncapsulatedFields();
        List<String> ran = new ArrayList<>();
        assertFalse(fields.admits(data, app, () -> ran.add("data")));
        assertFalse(fields.admits(size, app, () -> ran.add("size")));
        assertTrue(fields.admits(data, list, () -> ran.add("own package")));
        fields.open(data);
        assertEquals(List.of("data"), ran);
        assertTrue(fields.admits(data, app, () -> ran.add("after open")));
        fields.openAll(null);
        assertEquals(List.of("data", "size"), ran);
    }

    private static PointerAnalysisResult run(boolean encapsulated) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-encapsulated-fields:" + encapsulated);
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return whether elementData of an ArrayList allocated in main holds
     * an array allocated in main
     */
    private static boolean arraysOfMainIn(PointerAnalysisResult pta) {
        JField data = Objects.requireNonNull(World.get().getClassHierarchy()
                .getJREClass("java.util.ArrayList")).getDeclaredField("elementData");
        return pta.getObjects().stream()
                .filter(obj -> obj.getType().getName().equals("java.util.ArrayList") && inMain(obj))
                .flatMap(list -> pta.getPointsToSet(list, data).stream())
                .anyMatch(EncapsulatedFieldsTest::inMain);
    }

    private static Set<String> ownValues(PointerAnalysisResult pta) {
        JField own = Objects.requireNonNull(World.get().getClassHierarchy().getClass(MAIN))
                .getDeclaredField("own");
        return pta.getObjects().stream()
                .filter(obj -> obj.getType().getName().equals(MAIN))
                .flatMap(base -> pta.getPointsToSet(base, own).stream())
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static boolean inMain(Obj obj) {
        return obj.getContainerMethod()
                .map(m -> m.getSignature().equals(MAIN_METHOD))
                .orElse(false);
    }
}
