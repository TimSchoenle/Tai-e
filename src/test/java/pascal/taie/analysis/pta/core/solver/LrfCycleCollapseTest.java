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

import org.jspecify.annotations.Nullable;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Random;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The options {@code worklist-order:lrf} (s118 fx1) and
 * {@code pfg-cycle-collapse:true} (s118 fx2) together (s118 cb12): the
 * fixture differentials of {@link WorkListOrderTest} and
 * {@link CycleCollapseTest} give the same facts with both options on as
 * with both off, under ci, 1-obj, the test selector 1-mixed and the
 * trial-like options of both tests.
 */
class LrfCycleCollapseTest {

    private static final String BOTH = "worklist-order:lrf;" + CycleCollapseTest.ON;

    private static final String SHARE = "share-points-to-sets:true;";

    @TempDir
    private Path dir;

    @AfterEach
    void reset() {
        CycleCollapseTest.Probe.clear();
        World.reset();
    }

    /**
     * The fixtures of {@link WorkListOrderTest#everyOrderKeepsTheFacts}: the
     * CS methods, the CS call edges and the set of every variable.
     */
    @ParameterizedTest
    @CsvSource({"basic,Cycle,ci,", "basic,Cycle,1-obj,", "basic,Cycle,1-mixed,",
            "basic,LinkedQueue,ci,", "basic,LinkedQueue,1-obj,", "basic,LinkedQueue,1-mixed,",
            "basic,Dispatch2,ci,", "basic,Dispatch2,1-obj,", "basic,Dispatch2,1-mixed,",
            "fan,FanOut,ci,", "fan,FanOut,1-obj,", "fan,FanOut,1-mixed,",
            "basic,LinkedQueue,1-mixed,WL", "fan,FanOut,1-mixed,WL", "basic,Cycle,1-obj,WL",
            "basic,LinkedQueue,1-mixed,CC", "fan,FanOut,1-mixed,CC", "basic,Cycle,ci,CC",
            "basic,Dispatch2,1-obj,CC"})
    void theWorkListFixturesKeepTheirFacts(String fixtureDir, String main, String cs,
                                           @Nullable String trial) {
        String options = withNeeds(trial);
        List<String> off = WorkListOrderTest.facts(fixtureDir, main, cs, options);
        assertFalse(off.isEmpty(), "no facts");
        List<String> on = WorkListOrderTest.facts(fixtureDir, main, cs, options + BOTH);
        assertEquals(String.join("\n", off), String.join("\n", on), cs + " " + trial);
    }

    /**
     * The fixtures of {@link CycleCollapseTest}: its cycles program and its
     * random programs (seeds 0 to 9); the exported view always, the full
     * dump (every set, every PFG edge with its transfer) where no call hubs
     * link calls in another order.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ci,", "1-obj,", "1-mixed,", "ci,CC", "1-obj,CC", "1-mixed,CC",
            "1-mixed,WL"})
    void theCycleFixturesKeepTheirFacts(String setting) throws IOException {
        String[] parts = setting.split(",", -1);
        String options = "cs:" + parts[0] + ";" + withNeeds(parts[1]);
        boolean hubs = options.contains("call-hubs:true");
        long groups = 0;
        compile("Cycles", CycleCollapseTest.CYCLES);
        groups += assertSame("Cycles", options, hubs);
        for (int seed = 0; seed < 10; ++seed) {
            String main = "P" + seed;
            compile(main, CycleCollapseTest.program(main, new Random(seed)));
            groups += assertSame(main, options, hubs);
        }
        assertTrue(groups > 0, "no group: " + setting);
    }

    /**
     * @return the number of groups of the solve with both options
     */
    private int assertSame(String main, String options, boolean hubs) {
        solve(main, options);
        String off = CycleCollapseTest.Probe.exportView();
        String offFull = CycleCollapseTest.Probe.dump();
        solve(main, options + BOTH);
        assertEquals(off, CycleCollapseTest.Probe.exportView(), main + " " + options);
        if (!hubs) {
            assertEquals(offFull, CycleCollapseTest.Probe.dump(), main + " " + options);
        }
        return CycleCollapseTest.Probe.groupCount;
    }

    /**
     * @return the options of {@link CycleCollapseTest#NEEDS} and of the
     * trial-like options named by {@code trial} (none, {@code WL} for
     * {@link WorkListOrderTest#TRIAL}, {@code CC} for
     * {@link CycleCollapseTest#TRIAL}), each key once
     */
    private static String withNeeds(@Nullable String trial) {
        String trialOptions = switch (trial == null ? "" : trial) {
            case "" -> "";
            case "WL" -> WorkListOrderTest.TRIAL.replace(SHARE, "");
            case "CC" -> CycleCollapseTest.TRIAL;
            default -> throw new IllegalArgumentException(trial);
        };
        assertTrue(CycleCollapseTest.NEEDS.contains(SHARE), CycleCollapseTest.NEEDS);
        return CycleCollapseTest.NEEDS + trialOptions;
    }

    private void compile(String name, String code) throws IOException {
        Path file = dir.resolve(name + ".java");
        Files.writeString(file, code);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "-nowarn", "-Xlint:none", "--release", "8",
                "-d", dir.toString(), file.toString()));
    }

    private void solve(String main, String options) {
        CycleCollapseTest.Probe.clear();
        Main.main("-cp", dir.toString(), "-m", main, "-a",
                "pta=implicit-entries:false;only-app:true;" + options
                        + "plugins:[" + CycleCollapseTest.Probe.class.getName() + "];");
    }
}
