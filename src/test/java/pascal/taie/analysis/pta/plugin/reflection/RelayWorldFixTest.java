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
import pascal.taie.analysis.pta.MethodUtilPlugin;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.ClassHierarchy;

import java.util.Objects;
import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertNotNull;
import static org.junit.jupiter.api.Assertions.assertNull;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The MethodUtil relay in a world that only the closed-world builder fills
 * (the forName fix brings MethodUtil's trampoline in): no input class names
 * the trampoline, as in the client's world.
 */
class RelayWorldFixTest {

    private static final String ROOT = "src/test/resources/pta";

    private static final String DIR = ROOT + "/reflsound";

    private static final String TRAMPOLINE = "sun.reflect.misc.Trampoline";

    private static final String TRAMPOLINE_INVOKE = "<" + TRAMPOLINE + ": java.lang.Object invoke("
            + "java.lang.reflect.Method,java.lang.Object,java.lang.Object[])>";

    private static final String LEAK = "<RelayMethodUtilJdk: void leak(java.lang.reflect.Method,"
            + "java.lang.Object,java.lang.Object[])>";

    @Test
    void theTrampolineJoinsAndMethodUtilHasTheShape() {
        Main.buildWorld("-cp", DIR, "--input-classes", MethodUtilRelay.UTIL);
        assertNotNull(hierarchy().getClass(TRAMPOLINE));
        RelayShape shape = MethodUtilRelay.read(hierarchy());
        assertNull(shape.mismatch(), shape.mismatch());
    }

    @Test
    void methodUtilRuleRemovesOnlyOtherTargetsWithoutNamingTheTrampoline() {
        Set<String> off = edges(run(false));
        Set<String> on = edges(run(true));
        RelayShape shape = MethodUtilRelay.read(hierarchy());
        Invoke site = Objects.requireNonNull(shape.site(), shape.mismatch());
        String prefix = site + " -> ";
        Set<String> removed = new TreeSet<>(off);
        removed.removeAll(on);
        assertTrue(off.containsAll(on));
        assertTrue(removed.contains(prefix + LEAK), () -> "removed " + removed);
        assertTrue(removed.stream().allMatch(e -> e.startsWith(prefix)), removed::toString);
        assertTrue(on.contains(prefix + TRAMPOLINE_INVOKE), on::toString);
    }

    private static PointerAnalysisResult run(boolean rule) {
        String pta = String.join(";", "implicit-entries:false", "only-app:false",
                "distinguish-string-constants:all",
                "reflection-inference:string-constant",
                "reflection-members:true",
                "reflection-members-unify:true",
                "reflection-box-arguments:true",
                "reflection-relay-targets:" + rule,
                "plugins:[" + MethodUtilPlugin.class.getName() + "]");
        Main.main(new String[]{"-cp", ROOT, "-cp", DIR, "-m", "RelayMethodUtilJdk",
                "--input-classes", MethodUtilRelay.UTIL,
                "-a", PointerAnalysis.ID + "=" + pta});
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite() + " -> " + e.getCallee().getSignature())
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static ClassHierarchy hierarchy() {
        return World.get().getClassHierarchy();
    }
}
