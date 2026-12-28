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

package pascal.taie.analysis.pta.core.cs.selector;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.CsvSource;
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;

import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

/**
 * {@code selector-options}: an option takes effect or ends the analysis.
 * Fixture {@code pta/contextsensitivity/StaticHelper}.
 */
class SelectorOptionsTest {

    private static final String OWN = "cs:1-pascal.taie.analysis.pta.core.cs.selector.other.";

    private static final String WITH_OPTIONS = OWN + "OptionSelector";

    @Test
    void anOptionReachesTheSelector() {
        assertEquals(List.of(2, 2), receivers(WITH_OPTIONS));
        assertEquals(List.of(1, 1), receivers(WITH_OPTIONS
                + ";selector-options:[context-classes=org.example.|Static]"));
        assertEquals(List.of(2, 2), receivers(WITH_OPTIONS
                + ";selector-options:[context-classes=org.example.]"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"cs:ci", "cs:1-obj", "cs:2-call", "cs:1-hybrid",
            OWN + "OwnSelector", "cs:1-obj;advanced:collection",
            "cs:1-obj;advanced:zipper", "cs:1-obj;advanced:scaler",
            "cs:1-obj;advanced:mahjong"})
    void anOptionTheSelectorDoesNotReadIsRefused(String options) {
        assertRefused(options + ";selector-options:[context-classes=Static]",
                "does not read context-classes of");
    }

    @Test
    void onlyTheUnreadOptionIsNamed() {
        assertRefused(WITH_OPTIONS
                + ";selector-options:[context-classes=Static,context-clases=Static]",
                "does not read context-clases of");
    }

    @Test
    void anOptionTheSelectorReadsAndDropsIsRefused() {
        assertRefused(WITH_OPTIONS
                + ";selector-options:[context-classes=Static,forget=true]",
                "never applies context-classes of");
    }

    @ParameterizedTest
    @CsvSource(delimiter = ';', value = {
            "context-classes; needs a list of name=value",
            "context-classes=; needs a list of name=value",
            "=Static; needs a list of name=value",
            "context-classes=Static|; empty class name prefix",
            "context-classes=Static,context-classes=Other; twice"})
    void aMalformedOptionIsRefused(String given, String message) {
        assertRefused(WITH_OPTIONS + ";selector-options:[" + given + "]", message);
    }

    private static void assertRefused(String options, String message) {
        StringBuilder told = new StringBuilder();
        Throwable thrown = assertThrows(ConfigException.class, () -> receivers(options));
        for (; thrown != null; thrown = thrown.getCause()) {
            told.append(thrown.getMessage()).append('\n');
        }
        assertTrue(told.toString().contains(message), told.toString());
    }

    /**
     * @return the number of objects of the receiver of each hashCode call
     */
    private static List<Integer> receivers(String options) {
        Main.main("-cp", "src/test/resources/pta/contextsensitivity", "-m", "StaticHelper",
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;" + options);
        PointerAnalysisResult pta = World.get().getResult(PointerAnalysis.ID);
        JClass main = Objects.requireNonNull(
                World.get().getClassHierarchy().getClass("StaticHelper"));
        return Objects.requireNonNull(main.getDeclaredMethod("main")).getIR().invokes(false)
                .filter(i -> i.getMethodRef().getName().equals("hashCode"))
                .map(Invoke::getInvokeExp)
                .map(e -> pta.getPointsToSet(((InvokeInstanceExp) e).getBase()).size())
                .toList();
    }
}
