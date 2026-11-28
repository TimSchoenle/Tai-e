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
import org.junit.jupiter.api.condition.EnabledIfEnvironmentVariable;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

/**
 * Writes the results of the solver on fixtures (CI and CS call edges in
 * order, reachable methods, every Var and CSVar points-to set) to
 * {@code build/hash-order-snapshot.txt}, to compare a change that must
 * change no result with the tree before it. It asserts nothing itself (the
 * comparison is a diff of the two files), so it runs only on request: with
 * the environment variable {@code TAIE_HASH_ORDER_SNAPSHOT=1}.
 */
@EnabledIfEnvironmentVariable(named = "TAIE_HASH_ORDER_SNAPSHOT", matches = "1")
class HashOrderSnapshotTest {

    private static final String[][] FIXTURES = {
            {"blocks", "Blocks", "ci", ""}, {"blocks", "Blocks", "1-call", ""},
            {"blocks", "Blocks", "2-obj", ""},
            {"blocks", "Blocks", "2-obj", "share-points-to-sets:true"},
            {"blocks", "SharedCallee", "1-obj", ""}, {"hubs", "HubJoin", "1-call", ""},
            {"lambda", "LambdaMix", "2-obj", ""}, {"lambda", "Streams", "1-obj", ""},
            {"basic", "Dispatch", "2-obj", ""}, {"misc", "Zipper", "2-obj", "advanced:zipper"},
    };

    @Test
    void writeSnapshot() throws IOException {
        StringBuilder out = new StringBuilder();
        for (String[] f : FIXTURES) {
            List<String> more = f[3].isEmpty() ? List.of() : List.of(f[3]);
            CallHubsEquivalenceTest.Snapshot s = CallHubsEquivalenceTest.run(f[0], f[1], f[2], more);
            out.append(String.join(" ", f)).append('\n').append(s).append('\n');
        }
        Files.createDirectories(Path.of("build"));
        Files.writeString(Path.of("build", "hash-order-snapshot.txt"), out);
    }
}
