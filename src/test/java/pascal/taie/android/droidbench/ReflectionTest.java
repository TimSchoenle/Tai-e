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

package pascal.taie.android.droidbench;

import org.junit.jupiter.api.Disabled;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

public class ReflectionTest extends DroidBenchTest {

    static final String CATEGORY = "Reflection";

    /**
     * Tests for Reflection CATEGORY apk
     */
    @ParameterizedTest
    @ValueSource(strings = {
            "Reflection1",
            "Reflection2",
            "Reflection3",
            "Reflection5",
            "Reflection6",
            "Reflection7",
            "Reflection8",
            "Reflection9"
    })
    void test(String benchmark) {
        run(CATEGORY, benchmark);
    }

    /**
     * An app that virus scanners take for malware and delete, so that the test
     * ends with "Failed to infer Java version from APK manifest". It is NOT
     * tested. To run it, check the benchmarks out where no scanner deletes
     * files, for example in a container, and remove {@link Disabled}.
     */
    @Disabled("virus scanners delete the input from the benchmarks")
    @ParameterizedTest
    @ValueSource(strings = {
            "Reflection4"
    })
    void testDeletedByVirusScanner(String benchmark) {
        run(CATEGORY, benchmark);
    }
}
