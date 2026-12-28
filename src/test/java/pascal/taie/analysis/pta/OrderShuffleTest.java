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

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.Pointer;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * The solved result of each fixture does not depend on the order of the work
 * list and on the identity hash codes drawn: the solver's own order and
 * several seeds ({@code spd.order.*}) give equal results.
 */
public class OrderShuffleTest {

    private static final Path ROOT = Path.of("src/test/resources/pta");

    private static final String TAINT = "taint-config:src/test/resources/pta/taint/taint-config.yml;";

    /**
     * The options of the profile that change how facts are stored or linked.
     */
    private static final String PROFILE = "call-hubs:true;share-points-to-sets:true;"
            + "pack-cold-sets:4;pack-cold-deltas:4;lambda-shared-edges:true;"
            + "lambda-deterministic-order:true;";

    /**
     * Seeds of the poll order, and the identity hash codes drawn before.
     */
    static final int[][] ORDERS = {{1, 0}, {2, 1000}, {3, 77_777}};

    private static final Map<String, String> DIRS = new TreeMap<>(Map.ofEntries(
            Map.entry("arraystore", ""), Map.entry("arraystoredeltas", ""),
            Map.entry("basic", ""), Map.entry("blocks", ""), Map.entry("census", ""),
            Map.entry("contextsensitivity", ""),
            Map.entry("exception", "handle-invokedynamic:true;"),
            Map.entry("fan", ""), Map.entry("fandeltas", ""), Map.entry("getters", ""),
            Map.entry("hubs", "handle-invokedynamic:true;"),
            Map.entry("lambda", "handle-invokedynamic:true;"),
            Map.entry("misc", ""), Map.entry("reflection", ""),
            Map.entry("reflsound", "reflection-members:true;"),
            Map.entry("taint", TAINT), Map.entry("typefilter", "")));

    static Stream<Arguments> fixtures() {
        return DIRS.entrySet().stream().flatMap(e -> mains(e.getKey()).stream()
                .map(main -> Arguments.of(e.getKey(), main, e.getValue())));
    }

    private static List<String> mains(String dir) {
        try (Stream<Path> files = Files.list(ROOT.resolve(dir))) {
            List<String> mains = new ArrayList<>();
            for (Path file : files.sorted().toList()) {
                String name = file.getFileName().toString();
                if (name.endsWith(".java")
                        && Files.readString(file).contains("static void main(")) {
                    mains.add(name.substring(0, name.length() - ".java".length()));
                }
            }
            assertFalse(mains.isEmpty(), dir);
            return mains;
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    @ParameterizedTest
    @MethodSource("fixtures")
    void resultsDoNotDependOnTheOrder(String dir, String main, String options) {
        List<String> differing = new ArrayList<>();
        for (String cs : List.of("ci", "1-obj", "1-call", "1-type")) {
            for (String more : List.of("", PROFILE)) {
                String all = "only-app:true;" + options + more + "cs:" + cs;
                differing.addAll(compare(dir, main, all));
            }
        }
        assertEquals(List.of(), differing, dir + "/" + main);
    }

    /**
     * @return what differs between the solver's own order and each seed.
     */
    static List<String> compare(String dir, String main, String options) {
        return compare(dir + "/" + main, options, arguments(dir, main, options));
    }

    /**
     * @param program names the program and {@code options} the options in
     *                what is told
     */
    static List<String> compare(String program, String options, String[] arguments) {
        return compare(program, options, arguments, ORDERS);
    }

    /**
     * @param orders seeds and drawn hash codes, as in {@link #ORDERS}
     */
    static List<String> compare(String program, String options, String[] arguments,
                                int[][] orders) {
        Map<String, Set<String>> own = solve(arguments, null);
        assertTrue(own.containsKey("reached"), program);
        List<String> differing = new ArrayList<>();
        for (int[] order : orders) {
            Map<String, Set<String>> shuffled = solve(arguments, order);
            if (!own.equals(shuffled)) {
                differing.add(options + " seed " + order[0] + ": " + firstDifference(own, shuffled));
            }
        }
        return differing;
    }

    private static String firstDifference(Map<String, Set<String>> own,
                                          Map<String, Set<String>> shuffled) {
        Set<String> keys = new TreeSet<>(own.keySet());
        keys.addAll(shuffled.keySet());
        for (String key : keys) {
            Set<String> a = own.getOrDefault(key, Set.of());
            Set<String> b = shuffled.getOrDefault(key, Set.of());
            if (!a.equals(b)) {
                Set<String> onlyOwn = new TreeSet<>(a);
                onlyOwn.removeAll(b);
                Set<String> onlyShuffled = new TreeSet<>(b);
                onlyShuffled.removeAll(a);
                return key + ": only own order " + onlyOwn + ", only shuffled " + onlyShuffled;
            }
        }
        return "no difference";
    }

    /**
     * @param order the seed and the drawn hash codes, or null for the
     *              solver's own order
     */
    static Map<String, Set<String>> solve(String dir, String main, String options, int[] order) {
        return solve(arguments(dir, main, options), order);
    }

    private static String[] arguments(String dir, String main, String options) {
        return new String[]{"-cp", ROOT.toString(), "-cp", ROOT.resolve(dir).toString(),
                "-m", main, "-a", "pta=implicit-entries:false;" + options};
    }

    private static Map<String, Set<String>> solve(String[] arguments, int[] order) {
        if (order != null) {
            System.setProperty("spd.order.seed", Integer.toString(order[0]));
            System.setProperty("spd.order.hashes", Integer.toString(order[1]));
        }
        try {
            Main.main(arguments);
        } finally {
            System.clearProperty("spd.order.seed");
            System.clearProperty("spd.order.hashes");
        }
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        Map<String, Set<String>> result = new TreeMap<>();
        result.put("reached", strings(pta.getCSCallGraph().reachableMethods()));
        result.put("edges", strings(pta.getCSCallGraph().edges()
                .map(e -> e.getKind() + " " + e.getClass().getSimpleName() + " "
                        + e.getCallSite() + " -> " + e.getCallee())));
        // null and empty sets are the same fact
        addSets(result, pta.getCSVars());
        addSets(result, pta.getStaticFields());
        addSets(result, pta.getInstanceFields());
        addSets(result, pta.getArrayIndexes());
        return result;
    }

    private static void addSets(Map<String, Set<String>> result,
                                Collection<? extends Pointer> pointers) {
        for (Pointer pointer : pointers) {
            Set<String> objects = strings(pointer.objects());
            if (!objects.isEmpty()) {
                // two pointers may print alike
                result.computeIfAbsent("pts " + pointer, k -> new TreeSet<>()).addAll(objects);
            }
        }
    }

    private static Set<String> strings(Stream<?> elements) {
        return elements.map(Object::toString).collect(Collectors.toCollection(TreeSet::new));
    }
}
