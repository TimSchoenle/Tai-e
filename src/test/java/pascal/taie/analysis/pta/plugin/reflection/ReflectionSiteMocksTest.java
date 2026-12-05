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

import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.CallHubsEquivalenceTest;
import pascal.taie.analysis.pta.CallHubsEquivalenceTest.Snapshot;
import pascal.taie.analysis.pta.core.solver.CycleCollapseTest;
import pascal.taie.config.ConfigException;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-site-mocks} (B1-P, px/s118) is
 * {@code reflection-members-lazy: 0}: one member placeholder per member
 * retrieving call site and call context. A run with it equals a run with
 * threshold 0 (call edges, reached methods, every points-to set), it refuses
 * a threshold above 0, and {@code pfg-cycle-collapse} takes it (the same
 * result with collapse on as off, also when groups hold member placeholders).
 */
class ReflectionSiteMocksTest {

    private static final String MEMBERS = "reflection-members:true";

    private static final String SITE_MOCKS = "reflection-site-mocks:true";

    private static final String LAZY_ZERO = "reflection-members-lazy:0";

    @Test
    void theOptionIsThresholdZero() {
        assertEquals(0, ReflectionAnalysis.siteMocksThreshold(true, -1));
        assertEquals(0, ReflectionAnalysis.siteMocksThreshold(true, 0));
        assertEquals(-1, ReflectionAnalysis.siteMocksThreshold(false, -1));
        assertEquals(3, ReflectionAnalysis.siteMocksThreshold(false, 3));
        ConfigException refused = assertThrows(ConfigException.class,
                () -> ReflectionAnalysis.siteMocksThreshold(true, 2));
        assertTrue(refused.getMessage().startsWith("reflection-site-mocks"),
                refused.getMessage());
    }

    @ParameterizedTest
    @CsvSource({
            "reflsound, LazyGrowth, ci", "reflsound, LazyNamed, ci",
            "reflsound, MemberArrays, ci", "reflsound, TypeMatch, ci",
            "reflsound, LazyGrowth, 1-call", "reflsound, LazyNamed, 1-call"})
    void equalsThresholdZero(String dir, String main, String cs) {
        Snapshot lazy = CallHubsEquivalenceTest.run(dir, main, cs, List.of(MEMBERS, LAZY_ZERO));
        Snapshot site = CallHubsEquivalenceTest.run(dir, main, cs, List.of(MEMBERS, SITE_MOCKS));
        CallHubsEquivalenceTest.assertSameResults(lazy, site, dir + " " + main + " " + cs);
        assertTrue(site.pointsTo().values().stream().flatMap(Set::stream)
                        .anyMatch(o -> o.contains("LazyReflectionMetaObj")),
                main + ": no member placeholder");
    }

    @Test
    void refusesAThresholdAboveZero() {
        Throwable thrown = assertThrows(Throwable.class, () -> CallHubsEquivalenceTest.run(
                "reflsound", "LazyGrowth", "ci",
                List.of(MEMBERS, SITE_MOCKS, "reflection-members-lazy:2")));
        assertTrue(Stream.iterate(thrown, t -> t != null, Throwable::getCause)
                        .anyMatch(t -> String.valueOf(t.getMessage())
                                .startsWith("reflection-site-mocks")),
                thrown.toString());
    }

    /**
     * Results only: these fixtures form no group (cc3 run a1), so they show
     * that the option is accepted and changes nothing, not how groups treat
     * member placeholders; {@link #aGroupHoldsMemberPlaceholders} does that.
     */
    @ParameterizedTest
    @CsvSource({"LazyGrowth, ci", "LazyNamed, 1-call", "MemberArrays, ci"})
    void cycleCollapseTakesIt(String main, String cs) {
        collapseOffAndOn(main, cs);
    }

    @ParameterizedTest
    @CsvSource({"SiteMockCycle, ci", "SiteMockCycle, 1-call"})
    void aGroupHoldsMemberPlaceholders(String main, String cs) {
        Snapshot collapsed = collapseOffAndOn(main, cs);
        assertTrue(CycleCollapseTest.Probe.lastGroupCount() > 0,
                main + " " + cs + ": no group formed");
        assertTrue(collapsed.pointsTo().values().stream().flatMap(Set::stream)
                        .anyMatch(o -> o.contains("LazyReflectionMetaObj")),
                main + " " + cs + ": no member placeholder");
    }

    /**
     * Runs the fixture with collapse off and on, asserts equal results, and
     * leaves the groups of the run with collapse on in
     * {@link CycleCollapseTest.Probe}.
     *
     * @return the result with collapse on
     */
    private static Snapshot collapseOffAndOn(String main, String cs) {
        List<String> base = List.of(MEMBERS, SITE_MOCKS, "share-points-to-sets:true",
                "pfg-transfer-union:true");
        Snapshot off = CallHubsEquivalenceTest.run("reflsound", main, cs, base);
        List<String> on = new ArrayList<>(base);
        on.add("pfg-cycle-collapse:true");
        CycleCollapseTest.Probe.clear();
        Snapshot collapsed = CallHubsEquivalenceTest.run("reflsound", main, cs, on,
                List.of(CycleCollapseTest.Probe.class));
        CallHubsEquivalenceTest.assertSameResults(off, collapsed, main + " " + cs);
        return collapsed;
    }

    @AfterEach
    void clearProbe() {
        CycleCollapseTest.Probe.clear();
    }
}
