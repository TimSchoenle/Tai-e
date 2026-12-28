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
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.analysis.pta.core.cs.selector.other.FewSelector;
import pascal.taie.analysis.pta.plugin.reflection.FrameNamesPlugin;

import java.nio.file.Path;
import java.util.List;
import java.util.stream.IntStream;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * The options that split further calls, together: the contexts and all other
 * results do not depend on the order of the solve ({@link OrderShuffleTest}).
 */
class SplitsOrderTest {

    private static final String OPTIONS = String.join(";", "only-app:true",
            "cs:1-" + FewSelector.class.getName(),
            "function-site-contexts:closures", "throwable-receiver-contexts:true",
            "maker-result-types:[Box]",
            "owner-classes:[Owners$Player]", "receiver-classes:[Owners$Loop]",
            "owner-containers:[Box]",
            "owner-factories:[Owners$Supplier#make/0,Boxes#newBox/0]",
            "reflection-inference:string-constant", "reflection-caller-class:true",
            "plugins:[" + FrameNamesPlugin.class.getName() + "]");

    @Test
    void theResultDoesNotDependOnTheOrder(@TempDir Path classes) {
        assertEquals(List.of(), OrderShuffleTest.compare("Together", OPTIONS,
                new SplitsFixture(classes).arguments("Together", OPTIONS)));
    }

    /**
     * A method that {@code maker-result-types} and
     * {@code function-site-contexts} give the same context, whichever comes
     * first.
     */
    @Test
    void twoOptionsMayChooseTheSameContext(@TempDir Path classes) {
        assertSameInManyOrders(classes, "Chain", "maker-result-types:[Box]");
    }

    /**
     * The same for {@code map-compute-site-contexts}: one call runs a map of
     * the JDK and maps that only hand the function on to one.
     */
    @Test
    void aCallMayRunMapsOfTheJdkAndOthers(@TempDir Path classes) {
        assertSameInManyOrders(classes, "Mapped", "map-compute-site-contexts:true");
    }

    private static void assertSameInManyOrders(Path classes, String main, String option) {
        String options = String.join(";", "only-app:true", "cs:1-" + FewSelector.class.getName(),
                "function-site-contexts:closures", option);
        int[][] orders = IntStream.rangeClosed(1, 40)
                .mapToObj(seed -> new int[]{seed, seed * 1000}).toArray(int[][]::new);
        assertEquals(List.of(), OrderShuffleTest.compare(main, options,
                new SplitsFixture(classes).arguments(main, options), orders));
    }
}
