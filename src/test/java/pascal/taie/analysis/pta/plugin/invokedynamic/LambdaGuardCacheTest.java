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

package pascal.taie.analysis.pta.plugin.invokedynamic;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import pascal.taie.analysis.pta.plugin.invokedynamic.LambdaCreationContextsTest.Run;
import pascal.taie.language.classes.JMethod;

import java.io.IOException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Set;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The option {@value LambdaAnalysis#GUARD_CACHE_OPTION} (s120 pf1): the object
 * guard of the creation contexts keeps per object whether it is an object of
 * a creation context; the facts, the contexts, the demoted bodies and every
 * counter (refused objects included) are the same as without it. Fixtures of
 * {@link LambdaCreationContextsTest}: refused objects that demote bodies,
 * both forms of calls of demoted bodies, and a lazy member placeholder of a
 * creation context.
 */
class LambdaGuardCacheTest {

    private static final String VERIFY = "spd.lambda.creation.verify";

    private static final String CACHE = LambdaAnalysis.GUARD_CACHE_OPTION + ":true;";

    private static String previousVerify;

    @TempDir
    private Path dir;

    @BeforeAll
    static void verify() {
        previousVerify = System.setProperty(VERIFY, "true");
    }

    @AfterAll
    static void restore() {
        if (previousVerify == null) {
            System.clearProperty(VERIFY);
        } else {
            System.setProperty(VERIFY, previousVerify);
        }
    }

    /**
     * Solves {@code main} with and without the cache and compares both.
     *
     * @return the run with the cache
     */
    private Run assertSame(String main, String options, String rule) {
        Run off = LambdaCreationContextsTest.solve(dir.toString(), main, options, rule);
        Run on = LambdaCreationContextsTest.solve(dir.toString(), main, options + CACHE, rule);
        String label = main + " " + options + " " + rule;
        assertEquals(off.facts(), on.facts(), label);
        assertEquals(off.seen(), on.seen(), label);
        assertEquals(off.creations(), on.creations(), label);
        assertEquals(names(off.demoted()), names(on.demoted()), label);
        assertEquals(off.demotions(), on.demotions(), label);
        assertEquals(off.counters(), on.counters(), label);
        assertEquals(0, off.cachedObjects(), "no cache without the option: " + label);
        assertTrue(on.cachedObjects() > 0, "the cache is used: " + label);
        return on;
    }

    /**
     * @return the refused objects of the counters text of {@code run}
     */
    private static long refusedObjects(Run run) {
        Matcher m = Pattern.compile("refused_objects=(\\d+) ").matcher(run.counters());
        assertTrue(m.find(), run.counters());
        return Long.parseLong(m.group(1));
    }

    /**
     * @return the signatures of {@code methods}, sorted
     */
    private static List<String> names(Set<JMethod> methods) {
        List<String> names = new ArrayList<>();
        methods.forEach(m -> names.add(m.toString()));
        Collections.sort(names);
        return names;
    }

    private void compile(String name, String imports, String body) throws IOException {
        LambdaCreationContextsTest.compile(dir, name, imports, body);
    }

    @ParameterizedTest
    @CsvSource({"1-obj, '', true", "1-obj, client, true", "1-call, '', true",
            "1-type, client, true", "1-obj, client, all-static"})
    void refusedObjectsDemoteAndCountTheSame(String cs, String client, String rule)
            throws Exception {
        String options = "cs:" + cs + ";"
                + (client.isEmpty() ? "" : LambdaCreationContextsTest.CLIENT);
        boolean askedAgain = false;
        for (int[] lengths : new int[][]{{1, 1}, {30, 1}, {1, 30}}) {
            compile("Priv", "import java.security.*;\n",
                    LambdaCreationContextsTest.PRIV.formatted(
                            LambdaCreationContextsTest.hops("demote", lengths[0])
                                    + LambdaCreationContextsTest.hops("late", lengths[1])));
            Run on = assertSame("Priv", options, rule);
            if (rule.equals("true")) {
                assertTrue(on.demotions() > 0, options + " demotes");
                assertTrue(on.cachedContextObjects() > 0,
                        "objects of creation contexts are kept: " + on.counters());
                // each such object is decided once; a refusal beyond that
                // number came through the kept kind
                askedAgain |= refusedObjects(on) > on.cachedContextObjects();
            }
        }
        if (rule.equals("true")) {
            assertTrue(askedAgain, "a kept object of a creation context is refused again");
        }
    }

    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, client", "1-type, ''"})
    void bothFormsOfCallsOfDemotedBodiesAreTheSame(String cs, String client) throws Exception {
        String options = "cs:" + cs + ";"
                + (client.isEmpty() ? "" : LambdaCreationContextsTest.CLIENT);
        compile("Forms", "", LambdaCreationContextsTest.FORMS.formatted(
                LambdaCreationContextsTest.hops("demote", 30)
                        + LambdaCreationContextsTest.hops("late", 1)
                        + LambdaCreationContextsTest.hops("direct", 1)
                        + LambdaCreationContextsTest.hops("chain", 30)));
        assertSame("Forms", options, "true");
    }

    @ParameterizedTest
    @CsvSource({"1-obj, ''", "1-obj, client", "1-call, ''", "1-type, client"})
    void aPlaceholderOfACreationContextIsRefusedTheSame(String cs, String client)
            throws Exception {
        compile("Members", "", LambdaCreationContextsTest.LAZY);
        String options = "cs:" + cs + ";reflection-members-lazy:0;"
                + (client.isEmpty() ? "" : LambdaCreationContextsTest.CLIENT);
        assertSame("Members", options, "true");
    }
}
