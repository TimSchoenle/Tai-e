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
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.core.cs.element.CSObj;
import pascal.taie.analysis.pta.core.heap.NewObj;
import pascal.taie.config.ConfigException;

import java.util.Set;
import java.util.TreeSet;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * Option {@code lambda-new-heap-context} (fixture
 * {@code lambda/LambdaNewHeap}): the object of a constructor reference gets
 * the context of the calling method ({@code caller}, the default) or the
 * heap context the selector gives a plain {@code new} ({@code selector}).
 */
class LambdaNewHeapContextTest {

    private static final String CONSTRUCTED = "LambdaConstructedObj";

    @Test
    void theCallersContextMakesOneObjectPerCallingContext() {
        PointerAnalysisResult pta = run("caller");
        assertEquals(2, constructed(pta).size(), () -> constructed(pta).toString());
        assertEquals(1, plain(pta).size(), () -> plain(pta).toString());
    }

    @Test
    void theSelectorsHeapContextMakesAsManyObjectsAsAPlainNew() {
        PointerAnalysisResult pta = run("selector");
        assertEquals(plain(pta).size(), constructed(pta).size(), () -> constructed(pta).toString());
        assertEquals(1, constructed(pta).size(), () -> constructed(pta).toString());
    }

    @Test
    void theCallGraphIsTheSame() {
        Set<String> caller = edges(run("caller"));
        Set<String> selector = edges(run("selector"));
        assertEquals(caller, selector);
    }

    @Test
    void anotherValueIsRefused() {
        assertThrows(ConfigException.class, () -> run("empty"));
    }

    private static PointerAnalysisResult run(String heap) {
        Main.main("-cp", "src/test/resources/pta/lambda", "-m", "LambdaNewHeap",
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;cs:1-call;"
                        + "handle-invokedynamic:true;lambda-new-heap-context:" + heap);
        return World.get().getResult(PointerAnalysis.ID);
    }

    private static Set<String> constructed(PointerAnalysisResult pta) {
        return pta.getCSObjects().stream()
                .filter(o -> o.getObject().toString().contains(CONSTRUCTED))
                .map(CSObj::toString)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> plain(PointerAnalysisResult pta) {
        return pta.getCSObjects().stream()
                .filter(o -> o.getObject() instanceof NewObj
                        && o.getObject().getContainerMethod()
                        .map(m -> m.getName().equals("plain")).orElse(false))
                .map(CSObj::toString)
                .collect(Collectors.toCollection(TreeSet::new));
    }

    private static Set<String> edges(PointerAnalysisResult pta) {
        return pta.getCallGraph().edges()
                .map(e -> e.getCallSite() + " -> " + e.getCallee())
                .collect(Collectors.toCollection(TreeSet::new));
    }
}
