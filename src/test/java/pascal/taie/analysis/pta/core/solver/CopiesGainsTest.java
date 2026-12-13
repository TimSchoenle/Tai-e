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

package pascal.taie.analysis.pta.core.solver;

import org.junit.jupiter.api.Test;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JMethod;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Fixtures of the medium gains of option {@code copies-per-call-site}
 * (lane fx39): the shape of Gson's record adapter under the options of the
 * trial run (trial-options.txt, the pta options of the medium gate without
 * the client's jars and plugins, under {@code cs:ci}).
 */
class CopiesGainsTest {

    private static final String DIR = "src/test/resources/pta/copies";

    /**
     * A real run gives the record the HashMap, with the option and without.
     */
    @Test
    void recordAccumulatorPassesTheReadValueToTheRecord() throws IOException {
        Set<String> off = useTypes(run("RecordAcc", "copies-per-call-site:false;"));
        Set<String> on = useTypes(run("RecordAcc", "copies-per-call-site:true;"));
        System.out.println("fx39 RecordAcc off " + off + " on " + on);
        assertTrue(on.contains("java.util.HashMap"), () -> "on " + on);
        assertTrue(off.contains("java.util.HashMap"), () -> "off " + off);
    }

    /**
     * A clone() whose body the scope ignores ({@code only-app:true} here,
     * the gate's {@code analysed-libraries} in the medium run) passes nothing
     * with the option either, as without it: the call is an edge, nothing
     * flows through it, and no copy is made. The copyOf model is a plugin
     * that applies whatever the scope, in both modes (off it returns the
     * source), so its copy is left out of the comparison.
     */
    @Test
    void ignoredCloneMakesNoCopy() {
        String base = "cs:ci;implicit-entries:false;only-app:true;copies-per-call-site:";
        Main.main("-cp", DIR, "-m", "CopiesPerSite", "-a", PointerAnalysis.ID + "=" + base + "false;");
        PointerAnalysisResult offResult = World.get().getResult(PointerAnalysis.ID);
        Set<String> off = objectTexts(offResult);
        Main.main("-cp", DIR, "-m", "CopiesPerSite", "-a", PointerAnalysis.ID + "=" + base + "true;");
        PointerAnalysisResult onResult = World.get().getResult(PointerAnalysis.ID);
        Set<String> on = objectTexts(onResult);
        assertEquals(off, on);
        assertFalse(on.stream().anyMatch(o -> o.contains("ArrayCloneCopy")), on::toString);
    }

    private static Set<String> objectTexts(PointerAnalysisResult pta) {
        return pta.getObjects().stream().map(Object::toString)
                .filter(o -> !o.startsWith("ArrayGeneratedByCopyOfModel"))
                .collect(Collectors.toCollection(java.util.TreeSet::new));
    }

    static PointerAnalysisResult run(String main, String extra) throws IOException {
        String options = Files.readAllLines(Path.of(DIR, "trial-options.txt")).stream()
                .map(String::strip)
                .filter(line -> !line.isEmpty())
                .collect(Collectors.joining(";", "", ";"));
        Main.main("-cp", DIR, "-m", main, "-a", PointerAnalysis.ID + "=" + options + extra);
        return World.get().getResult(PointerAnalysis.ID);
    }

    /**
     * @return the types of the objects that the parameter of the fixture's
     * {@code use(Object)} points to
     */
    static Set<String> useTypes(PointerAnalysisResult pta) {
        JMethod use = Objects.requireNonNull(World.get().getMainMethod())
                .getDeclaringClass().getDeclaredMethod("use");
        return pta.getPointsToSet(Objects.requireNonNull(use).getIR().getParam(0)).stream()
                .map(o -> o.getType().getName())
                .collect(Collectors.toCollection(java.util.TreeSet::new));
    }
}
