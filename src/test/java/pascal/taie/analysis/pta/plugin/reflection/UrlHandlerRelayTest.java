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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JMethod;

import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * Option {@code reflection-relay-urlhandler} on fixture {@code urlhandler}
 * (class files of the icu URLHandler shape, sources in
 * {@code urlhandler-src}): a context-insensitive HashMap merges another
 * map's Methods into {@code handlers.get}; with the option (and the
 * fixture's class file pinned) the Method.invoke of {@code get(URL)} calls
 * only the static {@code get(URL)}; with the real pin, or with a class file
 * on the class path that names URLHandler and {@code handlers}, the option
 * stands down and the call keeps every target.
 */
class UrlHandlerRelayTest {

    private static final String DIR = "src/test/resources/pta/urlhandler";

    private static final String PEEK = "src/test/resources/pta/urlhandler-peek";

    private static final String HANDLER_FILE = DIR + "/com/ibm/icu/impl/URLHandler.class";

    private static final String ADMITTED = "<Handler1: com.ibm.icu.impl.URLHandler get(java.net.URL)>";

    private static final Set<String> ALL = Set.of(ADMITTED,
            "<Victim: java.lang.Object run(java.net.URL)>",
            "<Victim: java.lang.Object get(java.lang.String)>");

    /**
     * The plain call edge from the site to the JDK method itself.
     */
    private static final String METHOD_INVOKE =
            "<java.lang.reflect.Method: java.lang.Object invoke(java.lang.Object,java.lang.Object[])>";

    @AfterEach
    void restorePin() {
        UrlHandlerRelay.setTestPin(null);
    }

    @Test
    void withoutTheOptionTheInvokeCallsEveryMethodOfTheMergedMap() {
        assertAllKept(targets(false, false));
    }

    @Test
    void withTheOptionAndThePinTheInvokeCallsOnlyStaticGetOfUrl() throws IOException {
        UrlHandlerRelay.setTestPin(fixturePin());
        assertEquals(Set.of(ADMITTED), targets(true, false));
    }

    @Test
    void anotherPinStandsDown() {
        UrlHandlerRelay.setTestPin("0".repeat(64));
        assertAllKept(targets(true, false));
    }

    @Test
    void aClassFileNamingTheFieldStandsDown() throws IOException {
        UrlHandlerRelay.setTestPin(fixturePin());
        assertAllKept(targets(true, true));
    }

    @Test
    void theTargetsAndTheNeedle() throws IOException {
        UrlHandlerRelay.setTestPin(fixturePin());
        targets(false, false);
        JMethod admitted = method("Handler1", "get");
        JMethod run = method("Victim", "run");
        JMethod getString = method("Victim", "get");
        assertTrue(UrlHandlerRelay.isTarget(admitted), "Handler1.get");
        assertFalse(UrlHandlerRelay.isTarget(run), "Victim.run");
        assertFalse(UrlHandlerRelay.isTarget(getString), "Victim.get(String)");
        assertTrue(UrlHandlerRelay.names(Files.readAllBytes(Path.of(PEEK, "com/ibm/icu/impl/Peek.class"))));
        assertFalse(UrlHandlerRelay.names(Files.readAllBytes(Path.of(DIR, "Handler1.class"))));
    }

    private static JMethod method(String className, String name) {
        JClass c = Objects.requireNonNull(World.get().getClassHierarchy().getClass(className), className);
        return c.getDeclaredMethods().stream()
                .filter(m -> m.getName().equals(name))
                .findFirst()
                .orElseThrow();
    }

    private static String fixturePin() throws IOException {
        return RelayHoldersOwnNew.sha256(Files.readAllBytes(Path.of(HANDLER_FILE)));
    }

    /**
     * @return the callees of the Method.invoke in URLHandler.get
     */
    private static Set<String> targets(boolean option, boolean peek) {
        List<String> args = new ArrayList<>(List.of("-cp", DIR));
        if (peek) {
            args.addAll(List.of("-cp", PEEK));
        }
        args.addAll(List.of("-m", "UrlMain", "-a", PointerAnalysis.ID + "=cs:ci;implicit-entries:false;"
                + "only-app:false;distinguish-string-constants:all;reflection-inference:string-constant;"
                + "reflection-relay-urlhandler:" + option + ";"));
        Main.main(args.toArray(String[]::new));
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        return pta.getCallGraph().edges()
                .filter(e -> e.getCallSite().getContainer().getDeclaringClass().getName()
                        .equals(UrlHandlerRelay.HANDLER)
                        && e.getCallSite().getMethodRef().getName().equals("invoke"))
                .map(e -> e.getCallee().getSignature())
                .filter(callee -> !callee.equals(METHOD_INVOKE))
                .collect(Collectors.toSet());
    }

    /**
     * The fixture's three Methods are kept, among the Methods the analysed
     * JDK's own maps add, so the set is larger than the one target the rule
     * admits.
     */
    private static void assertAllKept(Set<String> targets) {
        assertTrue(targets.containsAll(ALL), "targets " + targets);
        assertTrue(targets.size() > 1, "targets " + targets);
    }
}
