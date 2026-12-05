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
import pascal.taie.analysis.pta.core.heap.Obj;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * {@code Field.set} gives a static final field nothing (fixture
 * {@code reflsound/FieldSetStaticFinal}): its specification refuses the
 * write. Static fields that are not final and instance final fields still get
 * the value.
 */
class FieldSetStaticFinalTest {

    private static final String MAIN = "FieldSetStaticFinal";

    private static final String OTHER = "FsfOther";

    private static final Set<String> INIT = Set.of("FsfInit");

    private static final Set<String> INIT_AND_VALUE = Set.of("FsfInit", "FsfValue");

    private static PointerAnalysisResult pta;

    @BeforeAll
    static void analyse() {
        String options = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true");
        Main.main("-cp", "src/test/resources/pta/reflsound", "-m", MAIN,
                "-a", PointerAnalysis.ID + "=" + options);
        pta = World.get().getResult(PointerAnalysis.ID);
    }

    @Test
    void aStaticFinalFieldKeepsWhatItsInitializerStored() {
        assertEquals(INIT, staticTypes(MAIN, "FINAL"));
    }

    @Test
    void aStaticFieldThatIsNotFinalGetsTheValue() {
        assertEquals(INIT_AND_VALUE, staticTypes(MAIN, "plain"));
    }

    @Test
    void anInstanceFinalFieldGetsTheValue() {
        JField own = field(MAIN, "own");
        Set<String> types = pta.getObjects().stream()
                .filter(o -> o.getType().getName().equals(MAIN))
                .flatMap(o -> pta.getPointsToSet(o, own).stream())
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new));
        assertEquals(INIT_AND_VALUE, types);
    }

    @Test
    void aStaticFinalFieldOfAnotherClassInTheSetKeepsItsValue() {
        assertEquals(INIT, staticTypes(OTHER, "OTHER_FINAL"));
        assertEquals(INIT_AND_VALUE, staticTypes(OTHER, "otherPlain"));
    }

    private static Set<String> staticTypes(String className, String fieldName) {
        return pta.getPointsToSet(field(className, fieldName)).stream()
                .map(Obj::getType)
                .map(Object::toString)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static JField field(String className, String fieldName) {
        JClass c = Objects.requireNonNull(World.get().getClassHierarchy().getClass(className), className);
        return Objects.requireNonNull(c.getDeclaredField(fieldName), fieldName);
    }
}
