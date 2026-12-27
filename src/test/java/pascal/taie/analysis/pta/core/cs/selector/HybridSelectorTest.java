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
import org.junit.jupiter.params.provider.ValueSource;
import pascal.taie.Main;
import pascal.taie.World;
import pascal.taie.analysis.pta.PointerAnalysis;
import pascal.taie.analysis.pta.PointerAnalysisResult;
import pascal.taie.analysis.pta.core.cs.selector.other.OwnSelector;
import pascal.taie.config.ConfigException;
import pascal.taie.ir.exp.InvokeInstanceExp;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.language.classes.JClass;

import java.util.List;
import java.util.Objects;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

/**
 * {@code cs:k-hybrid} and a selector class named in full. Fixture
 * {@code pta/contextsensitivity/StaticHelper}.
 */
class HybridSelectorTest {

    /**
     * Object sensitivity merges the static calls of main.
     */
    @Test
    void objectSensitivityMergesStaticCallers() {
        assertEquals(List.of(2, 2), receivers("1-obj"));
    }

    @ParameterizedTest
    @ValueSource(strings = {"1-hybrid", "2-hybrid-1h",
            "1-pascal.taie.analysis.pta.core.cs.selector.other.OwnSelector",
            "1-pascal.taie.analysis.pta.core.cs.selector.other.OwnSelector-0h"})
    void eachStaticCallKeepsItsOwnObject(String cs) {
        assertEquals(List.of(1, 1), receivers(cs));
    }

    @Test
    void aSelectorIsMadeByItsFullName() {
        assertEquals(OwnSelector.class, ContextSelectorFactory
                .makePlainSelector("1-" + OwnSelector.class.getName()).getClass());
    }

    @Test
    void anUnknownSelectorIsRefused() {
        assertThrows(ConfigException.class,
                () -> ContextSelectorFactory.makePlainSelector("1-org.example.Missing"));
        assertThrows(ConfigException.class,
                () -> ContextSelectorFactory.makePlainSelector("1-missing"));
    }

    /**
     * @return the number of objects of the receiver of each hashCode call
     */
    private static List<Integer> receivers(String cs) {
        Main.main("-cp", "src/test/resources/pta/contextsensitivity", "-m", "StaticHelper",
                "-a", PointerAnalysis.ID + "=implicit-entries:false;only-app:true;cs:" + cs);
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
