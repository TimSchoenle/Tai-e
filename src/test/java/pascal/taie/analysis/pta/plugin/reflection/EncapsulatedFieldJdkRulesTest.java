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
import pascal.taie.language.type.ClassType;
import pascal.taie.util.collection.Maps;

import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-encapsulated-fields-jdk-rules} (fixtures
 * {@code reflsound/EncapsulatedFieldJdkRules} and
 * {@code reflsound/EncapsulatedFieldUnseenOpener}): which stores of
 * encapsulated java. fields happen with both options off, with
 * {@code reflection-encapsulated-fields} and with the new option.
 */
class EncapsulatedFieldJdkRulesTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private enum Mode {
        OFF, OLD, JDK_RULES
    }

    /** The cases of fixture EncapsulatedFieldJdkRules: field, store method. */
    private static final List<String[]> CASES = List.of(
            new String[]{"java.awt.Cursor", "predefined", "EfjCursor", "subclassOpensProtectedStatic"},
            new String[]{"java.awt.Cursor", "predefined", "EfjCursor", "subclassSetsProtectedStatic"},
            new String[]{"java.io.Writer", "lock", "EfjWriter", "subclassOpensProtectedInstance"},
            new String[]{"java.util.concurrent.CopyOnWriteArrayList", "array", "EfjGson", "readIntoField"},
            new String[]{"java.util.ArrayList", "elementData", "EncapsulatedFieldJdkRules", "jdkOpens"},
            new String[]{"java.util.Vector", "elementData", "EfjReflective", "reflectiveOpen"});

    @Test
    void bothOptionsOffStoreEveryCase() {
        assertEquals(stores(true, true, true, true, true, true), run(Mode.OFF));
    }

    @Test
    void theOldModeBlocksTheSubclassOpenedProtectedStaticField() {
        assertEquals(stores(false, true, false, false, true, false), run(Mode.OLD));
    }

    @Test
    void theJdkRulesReleaseOnlyWhatCheckCanSetAccessibleLets() {
        assertEquals(stores(true, true, false, false, true, false), run(Mode.JDK_RULES));
    }

    @Test
    void anOpenerWhoseCallerIsUnknownOpensEveryFieldOnlyWithTheJdkRules() {
        String[] unseen = {"java.util.concurrent.CopyOnWriteArrayList", "array",
                "EncapsulatedFieldUnseenOpener", "main"};
        assertTrue(stored(runFixture("EncapsulatedFieldUnseenOpener", Mode.OFF), unseen), "off");
        assertFalse(stored(runFixture("EncapsulatedFieldUnseenOpener", Mode.OLD), unseen), "old mode");
        assertTrue(stored(runFixture("EncapsulatedFieldUnseenOpener", Mode.JDK_RULES), unseen),
                "jdk rules");
    }

    @Test
    void anArrayOpenerOutsideTheJdkOpensTheProtectedStaticFieldsOfItsJavaSuperclasses() {
        run(Mode.JDK_RULES);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        JClass cursor = Objects.requireNonNull(hierarchy.getJREClass("java.awt.Cursor"));
        JClass writer = Objects.requireNonNull(hierarchy.getJREClass("java.io.Writer"));
        JClass efjCursor = Objects.requireNonNull(hierarchy.getClass("EfjCursor"));
        JClass efjWriter = Objects.requireNonNull(hierarchy.getClass("EfjWriter"));
        JClass setter = Objects.requireNonNull(hierarchy.getClass("EfjSetter"));
        JField predefined = cursor.getDeclaredField("predefined");
        JField lock = writer.getDeclaredField("lock");
        EncapsulatedFields fields = new EncapsulatedFields(true);
        List<String> ran = new ArrayList<>();
        assertFalse(fields.admits(predefined, setter, () -> ran.add("predefined")));
        assertFalse(fields.admits(lock, setter, () -> ran.add("lock")));
        fields.openBy(lock, efjWriter);
        fields.openBy(predefined, efjWriter);
        assertEquals(List.of(), ran, "a protected instance field, a class that is no subclass");
        fields.openAllBy(efjWriter, null);
        assertEquals(List.of(), ran, "Writer has no protected static field");
        fields.openAllBy(efjCursor, null);
        assertEquals(List.of("predefined"), ran);
    }

    private static Map<String, Boolean> stores(boolean... expected) {
        Map<String, Boolean> stores = Maps.newLinkedHashMap();
        for (int i = 0; i < CASES.size(); i++) {
            stores.put(CASES.get(i)[3], expected[i]);
        }
        return stores;
    }

    private static Map<String, Boolean> run(Mode mode) {
        PointerAnalysisResult pta = runFixture("EncapsulatedFieldJdkRules", mode);
        Map<String, Boolean> stores = Maps.newLinkedHashMap();
        for (String[] c : CASES) {
            stores.put(c[3], stored(pta, c));
        }
        return stores;
    }

    private static PointerAnalysisResult runFixture(String main, Mode mode) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "handle-invokedynamic:true",
                "reflection-encapsulated-fields:" + (mode == Mode.OLD),
                "reflection-encapsulated-fields-jdk-rules:" + (mode == Mode.JDK_RULES));
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", main,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return whether field {@code c[0]#c[1]} holds an object allocated in
     * method {@code c[3]} of class {@code c[2]}
     */
    private static boolean stored(PointerAnalysisResult pta, String[] c) {
        JField field = Objects.requireNonNull(World.get().getClassHierarchy().getJREClass(c[0]))
                .getDeclaredField(c[1]);
        if (field.isStatic()) {
            return pta.getPointsToSet(field).stream().anyMatch(obj -> allocatedIn(obj, c));
        }
        return pta.getObjects().stream()
                .filter(base -> base.getType() instanceof ClassType type
                        && World.get().getTypeSystem().isSubtype(field.getDeclaringClass().getType(), type))
                .flatMap(base -> pta.getPointsToSet(base, field).stream())
                .anyMatch(obj -> allocatedIn(obj, c));
    }

    private static boolean allocatedIn(Obj obj, String[] c) {
        return obj.getContainerMethod()
                .map(m -> m.getDeclaringClass().getName().equals(c[2]) && m.getName().equals(c[3]))
                .orElse(false);
    }
}
