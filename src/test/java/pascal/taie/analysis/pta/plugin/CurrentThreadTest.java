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

package pascal.taie.analysis.pta.plugin;

import org.junit.jupiter.api.AfterAll;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;

import javax.tools.ToolProvider;
import java.io.IOException;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

/**
 * Option {@code current-thread-set-threads}, against the analysis without it
 * and against a run of the same program.
 */
class CurrentThreadTest {

    private static final String VIRTUAL = "java.lang.VirtualThread";

    private static final String PLATFORM = "java.lang.Thread";

    private static final String PROGRAM = """
            public class Threads {
                public static volatile Object direct;
                public static volatile Object byReference;
                public static volatile Object platform;
                public static void main(String[] args) throws Exception {
                    Thread own = new Thread(() -> platform = Thread.currentThread());
                    own.start();
                    own.join();
                    Thread virtual = Thread.ofVirtual().unstarted(() -> {
                        direct = Thread.currentThread();
                        java.util.function.Supplier<Object> current = Thread::currentThread;
                        byReference = current.get();
                    });
                    virtual.start();
                    virtual.join();
                }
            }
            """;

    @TempDir
    private static Path dir;

    private static final Map<String, Map<String, Set<String>>> SEEN = new TreeMap<>();

    @BeforeAll
    static void solve() throws IOException {
        assumeTrue(Runtime.version().feature() >= 21, "the test JDK has virtual threads");
        Path file = dir.resolve("Threads.java");
        Files.writeString(file, PROGRAM);
        assertEquals(0, ToolProvider.getSystemJavaCompiler().run(null, null, null,
                "--release", "21", "-d", dir.toString(), file.toString()));
        SEEN.put("off", solve("false"));
        SEEN.put("on", solve("true"));
    }

    @AfterAll
    static void reset() {
        World.reset();
    }

    /**
     * @return the types of the objects of each static field of the program,
     * and of the results of {@code Thread.currentCarrierThread()}
     */
    private static Map<String, Set<String>> solve(String option) {
        Main.main("-cp", dir.toString(), "-m", "Threads", "-a", PointerAnalysis.ID
                + "=implicit-entries:true;only-app:false;"
                + ThreadHandler.SET_THREADS_OPTION + ":" + option);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        ClassHierarchy hierarchy = World.get().getClassHierarchy();
        Map<String, Set<String>> result = new TreeMap<>();
        for (JField field : Objects.requireNonNull(hierarchy.getClass("Threads")).getDeclaredFields()) {
            result.put(field.getName(), pta.getPointsToSet(field).stream()
                    .map(obj -> obj.getType().getName())
                    .collect(Collectors.toCollection(TreeSet::new)));
        }
        JMethod carrier = Objects.requireNonNull(hierarchy.getJREMethod(
                "<java.lang.Thread: java.lang.Thread currentCarrierThread()>"));
        result.put("carrier", carrier.getIR().getReturnVars().stream()
                .flatMap(var -> pta.getPointsToSet(var).stream())
                .map(obj -> obj.getType().getName())
                .collect(Collectors.toCollection(TreeSet::new)));
        return result;
    }

    /** Without the option the current thread is never a virtual one. */
    @Test
    void withoutTheOptionTheVirtualThreadIsLost() {
        SEEN.get("off").forEach((where, types) -> assertFalse(types.contains(VIRTUAL), where));
    }

    @Test
    void aVirtualThreadIsTheCurrentThread() {
        assertTrue(SEEN.get("on").get("direct").contains(VIRTUAL), SEEN.toString());
        assertTrue(SEEN.get("on").get("byReference").contains(VIRTUAL), SEEN.toString());
    }

    /** The carrier of a virtual thread is a platform thread. */
    @Test
    void theCarrierThreadIsNoVirtualThread() {
        assertFalse(SEEN.get("on").get("carrier").isEmpty());
        assertEquals(SEEN.get("off").get("carrier"), SEEN.get("on").get("carrier"));
    }

    @Test
    void theOptionTakesNothingAway() {
        SEEN.get("off").forEach((where, types) ->
                assertTrue(SEEN.get("on").get(where).containsAll(types), where));
    }

    /** What a run sees is in the result. */
    @Test
    void theResultHoldsWhatARunSees() throws Exception {
        try (URLClassLoader loader = new URLClassLoader(new URL[]{dir.toUri().toURL()}, null)) {
            Class<?> program = loader.loadClass("Threads");
            program.getMethod("main", String[].class).invoke(null, (Object) new String[0]);
            Map<String, String> run = new TreeMap<>();
            for (String field : Set.of("direct", "byReference", "platform")) {
                run.put(field, program.getField(field).get(null).getClass().getName());
            }
            assertEquals(Map.of("direct", VIRTUAL, "byReference", VIRTUAL, "platform", PLATFORM), run);
            run.forEach((field, type) ->
                    assertTrue(SEEN.get("on").get(field).contains(type), field));
        }
    }
}
